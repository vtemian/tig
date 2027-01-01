import JournalStep
import BothHistories
import Handoff

namespace Tig.Power
open Tx Numbered Continuity

variable {v w : View} {p : Proposal} {raw : Bytes} {f g : Probe.Files}

structure Decoded (raw : Bytes) (f : Probe.Files) (v : View) : Prop where
  read : readLog raw = .ok (v.rows.map Prod.fst)
  closed : Closed f (v.rows.map Prod.fst)
  ground : Grounded f v.rows

def Valid (version : Version) := ∃ v, Decoded version.1 version.2 v

theorem certificate (h : Decoded raw f v) :
    raw = journalBytes v.log ∧ Recoverable f v.log ∧
    Correspondence.Admits f (MergeDecision.events v) := by
  have eq := (log_canonical h.read).1.trans (journal_projection v).symm
  have valid : ∀ b ∈ v.rows.reverse, b.1.valid = true :=
    fun b mem => decoded_rows h.read _ (List.mem_map_of_mem (List.mem_reverse.mp mem))
  obtain ⟨a,seed,all,_⟩ := WireCache.dictionary valid ""
  refine ⟨eq,⟨(closed_iff _ _).mp h.closed,v,rfl,h.ground,by rw [← eq]; exact h.read⟩,?_⟩
  have audit := (audit_exact (a.index seed) v.rows.reverse).trans v.checked
  have accepted := Correspondence.replay seed all
    (f := f) (fun b mem => h.ground b (List.mem_reverse.mp mem)) audit
  simpa only [MergeDecision.events,WireFrame.written,List.map_reverse] using accepted

-- A later writer may have a different cache. Authorization of the new
-- row depends only on the earlier journal fields and the new target.
theorem transfer (same : v.rows.map Prod.fst = w.rows.map Prod.fst) (e : Event) (guard) :
    check v.log e guard = check w.log e guard := by
  have length : v.log.length = w.log.length := by
    simpa [View.log,events] using congrArg List.length same
  have empty : v.log.isEmpty = w.log.isEmpty := by
    have test (xs : Journal) : xs.isEmpty = (xs.length == 0) := by cases xs <;> rfl
    rw [test,test,length]
  have hits : seen v.log = seen w.log := by
    have keys (u : View) :
        u.log.map Event.next = (u.rows.map Prod.fst).reverse.map Row.next := by
      simp only [View.log,events,← List.map_reverse,List.map_map]
      rfl
    have eq := (keys v).trans (by rw [same,← keys])
    funext id
    simpa [seen,List.any_map] using congrArg (fun xs => xs.any (· == id)) eq
  rw [check,check,← Wire.head_exact,← Wire.head_exact,same,valid,valid,empty,hits]

theorem extend_view (closed : Closed f (p.prior.rows.map Prod.fst)) (old : Grounded f v.rows)
    (same : v.rows.map Prod.fst = p.prior.rows.map Prod.fst)
    (written : Wire.Update p) (files : Installed f g p) : Valid (p.bytes,g) := by
  let next : Proposal := ⟨v,p.batch,p.row,p.target,p.guardID,(transfer same _ _).trans p.allowed⟩
  have rows : next.nextView.rows.map Prod.fst = p.prior.rows.map Prod.fst ++ [p.row] := by
    simp [next,Proposal.nextView,same]
  refine ⟨next.nextView,⟨by rw [rows]; exact written.2.2.1,by rw [rows]; exact files.preserves closed,?_⟩⟩
  intro b mem
  rcases List.mem_append.mp mem with prior | last
  · exact files.extendsFiles.auth (old _ prior)
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨files.stored,written.1,written.2.1⟩

theorem continued {start initial} (initially : Valid (start,initial))
    (future : History start initial raw f) : Valid (raw,f) := by
  induction future with
  | stop => exact initially
  | unchanged _ grow ih =>
    obtain ⟨v,h⟩ := ih
    exact ⟨v,h.read,h.closed.grow grow,fun b mem => grow.auth (h.ground _ mem)⟩
  | @publish prior p before after _ read written files ih =>
    obtain ⟨v,h⟩ := ih
    have same := Except.ok.inj (h.read.symm.trans read)
    exact extend_view (same ▸ h.closed) h.ground same written files

def Available (installed : Probe.Files) (name expected receipt : String) (version : Version) :=
  ∃ (v : View) (tip : String), Decoded version.1 version.2 v ∧
    Extends installed version.2 ∧ seen v.log receipt = true ∧ head name v.log = some tip ∧
    Path version.2 receipt tip ∧ tip ≠ expected

def Retained (installed : Probe.Files) (raw : Bytes) (name expected receipt : String) :=
  ∀ s, Run (raw,installed) s → Available installed name expected receipt s.1 ∧
    Available installed name expected receipt s.2

theorem available {final : Version} (written : Wire.Update p) (files : Installed f g p)
    (closed : Closed f (p.prior.rows.map Prod.fst)) (initial : Valid (p.bytes,g))
    (later : Follows (p.bytes,g) final) :
    Available g p.row.name p.row.expected p.row.next final := by
  obtain ⟨v,h⟩ := continued initial later
  have kept := survived written files closed later
  obtain ⟨_,eq,_,last,tip,path⟩ := reloaded kept h.read
  have pub : seen v.log p.row.next = true := by
    have mem : p.row ∈ v.rows.map Prod.fst := by simp [eq]
    obtain ⟨pair,m,same⟩ := List.mem_map.mp mem
    exact List.any_eq_true.mpr ⟨bindEvent pair,
      List.mem_map_of_mem (List.mem_reverse.mpr m),by simp [bindEvent,Row.attach,same]⟩
  rw [Wire.head_exact] at tip
  refine ⟨v,last,h,kept.1,pub,tip,path,?_⟩
  -- Supply the separate journal to the reader without changing objects.
  let image : Image := ⟨v.log,v.log⟩
  have grow := image.keeps final.2
  obtain ⟨bytes,cert,_⟩ := certificate h
  have disk : OnDisk (image.files final.2) v :=
    ⟨final.1,by rw [bytes]; rfl,h.read,fun b m => grow.auth (h.ground _ m)⟩
  exact passed ⟨files.stored,written.1,written.2.1⟩ (first_parent p) kept.1 cert.1
    path pub grow (complete (open_iff.mpr disk))

theorem retained (written : Wire.Update p) (files : Installed f g p)
    (closed : Closed f (p.prior.rows.map Prod.fst)) (ground : Grounded f p.prior.rows) :
    Retained g p.bytes p.row.name p.row.expected p.row.next := by
  have good := extend_view closed ground rfl written files
  intro s run
  have paths := both run
  exact ⟨available written files closed good paths.1,available written files closed good paths.2⟩

end Tig.Power
