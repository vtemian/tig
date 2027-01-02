import Refusal
import PrepareErrors

namespace Tig

attribute [local instance] probeLaws

-- An occupied name conflicts after the target read, even when both
-- creators request the same target. A failed read still has priority.
theorem fork_conflict_iff {f v name id} :
    Probe.inspect f (fork v name id) = .error "conflict" ↔
      validRef name = true ∧ (∃ s, Probe.inspect f (loadSnapshot [] id) = .ok s) ∧
        ∃ tip, head name v.log = some tip := by
  refine ⟨fork_refused, ?_⟩
  rintro ⟨valid,⟨s,read⟩,tip,occupied⟩
  let row : Row := ⟨name,"",id⟩
  have mismatch : head (row.attach s).name v.log ≠ (row.attach s).expected := by
    change head name v.log ≠ none
    rw [occupied]
    simp
  have refused := stale (g := none) mismatch
  change Probe.inspect f (prepare v [] row none) = _
  have ok : validRef row.name = true := valid
  simp only [prepare,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  have got : Probe.inspect f (loadSnapshot [] row.next) = .ok s := read
  rw [pure_bind,Probe.inspect_bind,got]
  simp only [Bind.bind,Except.bind]
  split <;> first | rfl | rename_i eq; rw [refused] at eq; contradiction

-- The loser can target any previously published snapshot. The winner
-- need not still be the tip, nor be the most recent writer on any ref.
theorem branch_after {f w name id} {winner : Event} {prior later : Journal}
    (names : Probe.Names f) (opened : Probe.inspect f openView = .ok w)
    (healthy : ClosedLog f w.log) (valid : validRef name = true)
    (published : seen prior id = true)
    (history : w.log = later ++ winner :: prior) (won : winner.name = name) :
    Refuses f (.branch name id) := by
  have live : seen w.log id = true := by
    simp [history,seen,show prior.any (·.next == id) = true from published]
  obtain ⟨s,auth,_⟩ := healthy.published live
  have taken : ∃ tip, head name w.log = some tip := by
    rw [history]
    clear history
    induction later with
    | nil => exact ⟨winner.next,by simp [head,won]⟩
    | cons e more ih =>
      by_cases same : e.name = name
      · exact ⟨e.next,by simp [head,same]⟩
      · simpa [head,same] using ih
  have refused := (fork_conflict_iff (f := f) (v := w) (name := name) (id := id)).mpr
    ⟨valid,⟨s,readable_root auth⟩,taken⟩
  apply command_refuses names
  intro data
  rw [Command.plan,Probe.inspect_bind,opened]
  change Probe.inspect f (fork w name id >>= _) = _
  rw [Probe.inspect_bind,refused]
  rfl

end Tig
