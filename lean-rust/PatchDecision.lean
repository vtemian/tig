import EditDecision
import BuildOrder

namespace Tig.PatchDecision
open Numbered

variable {dir : UInt32} {v : View} {name id : String} {parse : Unit → Result Patch}
  {t rest : Trace} {out : Result Proposal} {p : Proposal}

def Passed (v : View) (name id : String) :=
  Probe.Precheck v name id = none ∧ hexWord 64 id = true ∧
  WireIndex.lastID (utf8 name) [] (Correspondence.sequence (v.rows.reverse.map Prod.fst)).reverse = utf8 id ∧
  ∀ (a : Dictionary) (seed : a.Seeded), a.Covers v.rows.reverse →
    ∃ b, a.Keeps b ∧ WireCheck.Expected b (entries (a.index seed) v.rows.reverse)
      (utf8 name) (utf8 id) (hexWord 64 id) none

theorem passed (ok : Probe.Precheck v name id = none) : Passed v name id := by
  refine ⟨ok,?_⟩
  rw [WireCheck.precheck] at ok
  unfold WireCheck.check at ok
  split at ok
  · next valid =>
    split at ok
    · next tip =>
      refine ⟨valid,tip,?_⟩
      intro a seed cover
      obtain ⟨hit,grow,_⟩ := a.interned (utf8 name)
      have found := WireIndex.tip_after seed (Correspondence.actual seed cover) grow hit
      rw [tip] at found
      have present : (cursor (entries (a.index seed) v.rows.reverse)).1 ≠ 0 := by
        rw [(Permit.frame seed cover).1]
        cases eq : v.rows.reverse with
        | nil =>
          rw [eq] at tip
          have blank : id = "" := utf8_injective tip.symm
          subst id; contradiction
        | cons => simp [entries]
      refine ⟨_,grow,?_⟩
      rw [WireCheck.Expected,if_pos valid]
      exact ⟨_,_,hit,found,by rw [if_neg present,if_pos rfl]⟩
    · contradiction
  · contradiction

def Staged (dir : UInt32) (edits : Patch) (t : Trace) (pending : Batch) :=
  ∃ xs : List Trial, t = xs.flatMap Trial.calls ∧ Trial.Series dir [] xs pending ∧
    xs.map Trial.raw = Trial.blobs edits ∧ Probe.Stage dir t [] pending ∧
    ∀ key, Planning.Named dir [] t pending (xs.map (Grant.blob ∘ Trial.raw)) key

theorem staged {edits xs pending} (steps : Trial.Series dir [] xs pending)
    (same : xs.map Trial.raw = Trial.blobs edits) :
    Staged dir edits (xs.flatMap Trial.calls) pending :=
  ⟨xs,rfl,steps,same,Probe.series steps,Planning.blobs steps⟩

def Stopped (dir : UInt32) (v : View) (name id : String) (parse : Unit → Result Patch)
    (t : Trace) (e : String) :=
  (Probe.Precheck v name id = some e ∧ t = []) ∨
    (Passed v name id ∧ ((parse () = .error e ∧ t = []) ∨
      ∃ edits, parse () = .ok edits ∧ Probe.FailedBlob dir [] edits t e))

def Started (dir : UInt32) (v : View) (name id : String) (parse : Unit → Result Patch)
    (t : Trace) (edits : Patch) (pending : Batch) (tail : Trace) :=
  Passed v name id ∧ parse () = .ok edits ∧ Payloads.work (parse ()).toOption =
    some (Trial.expected edits,Payloads.objects (Trial.blobs edits)) ∧
  ∃ pre, t = pre ++ tail ∧ Staged dir edits pre pending

theorem planned (run : Script.Runs ((v.patch name id parse).run dir) t out) :
    (∃ e, out = .error e ∧ Stopped dir v name id parse t e) ∨
    ∃ edits pending tail, Started dir v name id parse t edits pending tail ∧
      Probe.EditTrace dir v name id "" none pending (Trial.expected edits) tail out := by
  have observed := Probe.patch_trace run
  unfold Probe.PatchTrace at observed
  split at observed
  · next check => exact .inl ⟨_,observed.2,.inl ⟨check,observed.1⟩⟩
  · next check =>
    split at observed
    · next parsed =>
      exact .inl ⟨_,observed.2,.inr ⟨passed check,.inl ⟨parsed,observed.1⟩⟩⟩
    · next parsed =>
      rcases observed with ⟨e,eq,bad⟩ | ⟨xs,pending,tail,eq,steps,same,edit⟩
      · exact .inl ⟨e,eq,.inr ⟨passed check,.inr ⟨_,parsed,bad⟩⟩⟩
      · exact .inr ⟨_,pending,tail,⟨passed check,parsed,by rw [parsed]; rfl,
          _,eq,staged steps same⟩,edit⟩

def Accepted (dir : UInt32) (v : View) (name id : String) (parse : Unit → Result Patch)
    (t : Trace) (p : Proposal) :=
  ∃ edits pending tail, Started dir v name id parse t edits pending tail ∧
    EditDecision.Accepted dir v name id "" none pending (Trial.expected edits) tail p ∧
    ∃ dirty tree, Permit.Passed dir t p (Permit.layouts (Trial.blobs edits) dirty
      ⟨id,"",sortedByKey tree⟩)

theorem approved (run : Script.Runs ((v.patch name id parse).run dir) t (.ok p)) :
    Accepted dir v name id parse t p := by
  rcases planned run with ⟨_,bad,_⟩ | ⟨edits,pending,tail,start,edit⟩
  · contradiction
  obtain ⟨other,dirty,tree,parsed,allowed⟩ := Permit.patch run
  have eq := Except.ok.inj (parsed.symm.trans start.2.1)
  subst other
  exact ⟨edits,pending,tail,start,EditDecision.approved_edit edit,dirty,tree,allowed⟩

theorem returned {answer}
    (h : Script.Runs (transact dir (Writing.submit (v.patch name id parse))) t answer) :
    (∃ e, answer = .error e ∧ Probe.Walk dir t ∧
      (Stopped dir v name id parse t e ∨
        ∃ edits pending tail, Started dir v name id parse t edits pending tail ∧
          EditDecision.Rejected dir v name id "" none pending (Trial.expected edits) tail e)) ∨
    ∃ pre p rest, t = pre ++ rest ∧ Accepted dir v name id parse pre p ∧
      Recording.Outcome p dir rest answer := by
  obtain ⟨_,out,_,rfl,run,last⟩ := Writing.completed h
  rcases planned run with ⟨e,rfl,bad⟩ | ⟨edits,pending,tail,start,edit⟩
  · cases last; rw [List.append_nil]; exact .inl ⟨_,rfl,Probe.walk run,.inl bad⟩
  rcases EditDecision.returned edit last with ⟨e,rfl,bad,rfl,rfl⟩ | ⟨p,rfl,_,done⟩
  · rw [List.append_nil]
    exact .inl ⟨e,rfl,Probe.walk run,.inr ⟨edits,pending,tail,start,bad⟩⟩
  · exact .inr ⟨_,p,_,rfl,approved run,done⟩

theorem order {bytes}
    (h : Script.Runs (transact dir (Writing.submit (v.patch name id parse))) t (.ok bytes)) :
    ∃ pre p rest sync, t = pre ++ rest ∧ Accepted dir v name id parse pre p ∧
      validRef name = true ∧ bytes = idLine p.row.next ∧
      OrderedInstall.Ordered p dir rest sync ∧ sync.errno = 0 := by
  obtain ⟨_,out,_,rfl,run,last⟩ := Writing.completed h
  rcases planned run with ⟨_,rfl,_⟩ | ⟨_,_,_,_,edit⟩
  · cases last
  obtain ⟨p,rfl,_,_,valid,body,sync,done,ok⟩ := EditDecision.order edit last
  exact ⟨_,p,_,sync,rfl,approved run,valid,body,done,ok⟩

theorem active {w q k z}
    (cut : Script.At (transact dir (Writing.submit (v.patch name id parse))) w t (.ask q k) z) :
    (Passed v name id ∧ ∃ edits, parse () = .ok edits ∧
      (Probe.Pointed dir (stagePatch [] edits) t q ∨
       ∃ pending tail, Started dir v name id parse t edits pending tail ∧
         Probe.Active dir tail q)) ∨
    ∃ p pre tail r, t = pre ++ tail ∧ Accepted dir v name id parse pre p ∧
      Script.Partial (p.install dir) (tail ++ [(q,r)]) := by
  rcases Writing.active cut with h | ⟨p,pre,tail,r,eq,ran,part⟩
  · obtain ⟨current,edits,parsed,next⟩ := h.patch
    refine .inl ⟨passed current,edits,parsed,?_⟩
    rcases next with before | ⟨_,_,_,eq,steps,same,edit⟩
    · exact .inl before
    exact .inr ⟨_,_,⟨passed current,parsed,by rw [parsed]; rfl,_,eq,staged steps same⟩,
      edit.active (Probe.Objects.edit _ _ _ _ _ _ _)⟩
  · exact .inr ⟨p,pre,tail,r,eq,approved ran,part⟩

end Tig.PatchDecision
