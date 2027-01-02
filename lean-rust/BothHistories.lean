import StoredHistory
import Acknowledgements

namespace Tig.Continuity

theorem event_rows (v : View) :
    v.log.reverse.map Event.row = v.rows.map Prod.fst := by
  simp only [View.log,events,← List.map_reverse,List.reverse_reverse,List.map_map]
  apply List.map_congr_left
  rintro ⟨⟨name,expected,id⟩,s⟩ _
  by_cases empty : expected.isEmpty = true
  · rw [empty_expected empty]; rfl
  · simp [Event.row,bindEvent,Row.attach,empty]

theorem previous {j f} {v : View} (valid : Recoverable f j) (same : j = v.log) :
    readLog (journalBytes j) = .ok (v.rows.map Prod.fst) := by
  obtain ⟨_,w,eq,_,read⟩ := valid
  rw [← event_rows w,eq] at read
  rw [← event_rows v,← same]
  exact read

-- A cut before the first barrier cannot commit a previous writer's
-- uncertain journal. After the barrier, the preceding visible journal
-- and all new objects are durable even if the new journal is lost.
theorem histories {base f i d l start initial}
    (run : FileSessions Admitted base f i d l)
    (saved : Recoverable f base.durable) (live : Recoverable f base.live)
    (past : History start initial (journalBytes base.durable) f)
    (now : History start initial (journalBytes base.live) f) :
    History start initial (journalBytes i.durable) d ∧
      History start initial (journalBytes i.live) d := by
  induction run with
  | start => exact ⟨past,now⟩
  | @cut prev old files p pre kept earlier same fresh ok front sub synced ih =>
    cases barrier : crossed pre with
    | false =>
      rw [unchanged (before_barrier fresh.separate front barrier)]
      exact ih
    | true =>
      rw [synced barrier]
      obtain ⟨_,current,extra⟩ := recoverable_cuts earlier saved live
      have prior := ih.2.unchanged extra
      have keep := extra.trans (fresh.preserves (List.Subset.refl _))
      have older := ih.1.unchanged keep
      have existing := ih.2.unchanged keep
      have newer : History start initial (journalBytes (installed p)) (overlay files p.batch) := by
        rw [p.projection]
        exact .publish prior (previous current same) (Wire.update ok) (placed ok)
      rcases classify p prev fresh.separate front with eq | eq | eq | eq <;> rw [eq]
      · exact ⟨older,existing⟩
      · exact ⟨existing,existing⟩
      · exact ⟨existing,newer⟩
      · exact ⟨newer,newer⟩
  | crash survives _ more _ ih =>
    cases survives
    · exact ⟨ih.1.unchanged more,ih.1.unchanged more⟩
    · exact ⟨ih.2.unchanged more,ih.2.unchanged more⟩

theorem both {j objects i d l}
    (initial : Recoverable objects j)
    (run : FileSessions Admitted ⟨j,j⟩ objects i d l) :
    History (journalBytes j) objects (journalBytes i.durable) d ∧
      History (journalBytes j) objects (journalBytes i.live) d :=
  histories run initial initial .stop .stop

theorem retained {p f i d l g}
    (ok : Admitted f p) (old : ClosedLog f p.prior.log)
    (future : FileSessions Admitted ⟨installed p,installed p⟩ (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g) :
    Survived (overlay f p.batch) g (journalBytes (i.crash survives))
      (p.prior.rows.map Prod.fst ++ [p.row]) p.row.name p.row.next := by
  have two := both (ok.installs old) future
  rw [p.projection] at two
  have trace : History p.bytes (overlay f p.batch) (journalBytes (i.crash survives)) d := by
    cases survives
    · exact two.1
    · exact two.2
  exact survived (Wire.update ok) (placed ok) ((closed_iff _ _).mpr old) (trace.unchanged saved)

theorem first_parent (p : Proposal) (update : p.row.expected ≠ "") :
    p.target.first = p.row.expected := by
  have expected : p.event.expected = some p.row.expected := by
    change (if p.row.expected.isEmpty then none else some p.row.expected) = _
    rw [if_neg (fun h => update (empty_expected h))]
  have first := parent p.allowed ((eq_of_beq ((authorized ..).mp p.allowed).1).trans expected)
  change (if p.target.first.isEmpty then none else some p.target.first) = some p.row.expected at first
  split at first
  · contradiction
  exact Option.some.inj first

-- Derive the stale precondition from stored bytes, for either journal.
-- This also covers creation, where the expected ID is the empty string.
theorem moved {p f i d l g}
    (ok : Admitted f p) (old : ClosedLog f p.prior.log)
    (future : FileSessions Admitted ⟨installed p,installed p⟩ (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) :
    ∃ (v : View) (tip : String), Probe.inspect g openView = .ok v ∧ v.log = i.crash survives ∧
      head p.row.name v.log = some tip ∧ Path g p.row.next tip ∧ tip ≠ p.row.expected := by
  have cert := ok.installs old
  obtain ⟨v,selected,disk,_⟩ := restart_recovery future cert cert survives saved file
  have read := open_iff.mpr disk
  have kept := retained ok old future survives saved
  obtain ⟨_,fromFile,parsed,_⟩ := disk
  rw [Option.some.inj (fromFile.symm.trans file)] at parsed
  obtain ⟨more,eq,closed,last,headOK,path⟩ := reloaded kept parsed
  have pub : seen v.log p.row.next = true := by
    have mem : p.row ∈ v.rows.map Prod.fst := by simp [eq]
    obtain ⟨pair,h,same⟩ := List.mem_map.mp mem
    exact List.any_eq_true.mpr ⟨bindEvent pair,
      List.mem_map_of_mem (List.mem_reverse.mpr h),by simp [bindEvent,Row.attach,same]⟩
  rw [Wire.head_exact] at headOK
  exact ⟨v,last,read,selected,headOK,path,passed ok.1.target (first_parent p) kept.1
    ((closed_iff _ _).mp closed) path pub (.refl _) (complete read)⟩

theorem cli_stale_after {p f i d l g}
    (ok : Admitted f p) (old : ClosedLog f p.prior.log)
    (future : FileSessions Admitted ⟨installed p,installed p⟩ (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives)))
    (valid : hexWord 64 p.row.expected = true) :
    (∀ cmd, Refuses g (.edit cmd p.row.name p.row.expected)) ∧
      (∀ incoming guard, Refuses g (.merge p.row.name p.row.expected incoming guard)) := by
  obtain ⟨v,tip,read,_,latest,_,diff⟩ := moved ok old future survives saved file
  have ne : head p.row.name v.log ≠ some p.row.expected := by simp [latest,diff]
  constructor
  · intro cmd
    apply command_refuses (names_consistent _)
    intro data
    rw [Command.plan,EditCommand.plan,Probe.inspect_bind,read]
    change Probe.inspect g (v.patch _ _ _ >>= _) = _
    rw [patch_stale _ _ _ _ valid ne]
    rfl
  · intro incoming guard
    apply command_refuses (names_consistent _)
    intro data
    rw [Command.plan,mergePlan,Probe.inspect_bind,read]
    change Probe.inspect g (v.mergeInto _ _ _ _ >>= _) = _
    rw [View.mergeInto,preflight_stale _ _ _ valid ne]
    rfl

end Tig.Continuity
