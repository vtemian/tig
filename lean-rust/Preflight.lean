import Duplicate
import Refusal

namespace Tig

-- Appending the exact continuation to a completed probe does not
-- need a file model or a second set of host replies.
theorem Probe.then_run {α β} {p : Probe α} {k : α → Probe β} {dir t a rest out}
    (first : Script.Runs (p.run dir) t (.ok a))
    (next : Script.Runs ((k a).run dir) rest out) :
    Script.Runs ((p >>= k).run dir) (t ++ rest) out := by
  induction p generalizing t with
  | done => cases first; exact next
  | fail => cases first
  | read key after ih =>
    simp only [Probe.run,Bind.bind,Probe.thenDo,Script.thenDo,Script.call,Pure.pure] at first ⊢
    cases first with
    | @ask _ _ f _ _ h =>
      apply Script.Runs.ask
      by_cases absent : f.errno = 2
      · simp [absent] at h ⊢
        exact ih _ h
      · by_cases opened : f.errno = 0
        · simp [opened] at h ⊢
          cases h with
          | ask h =>
            cases h with
            | ask h =>
              apply Script.Runs.ask
              apply Script.Runs.ask
              dsimp only at h ⊢
              split at h
              · cases h
              · next good => rw [if_neg good]; exact ih _ h
        · simp [absent,opened] at h
          cases h

theorem Script.Runs.exhausted {α} {p : Script α} {t a more b}
    (ended : Runs p t a) (other : Runs p (t ++ more) b) : more = [] ∧ a = b := by
  induction ended with
  | done => rw [List.nil_append] at other; cases other; exact ⟨rfl,rfl⟩
  | ask _ ih =>
    rw [List.cons_append] at other
    cases other with
    | ask later => exact ih later

namespace Patch.Spec

-- Apply the exact priority of View.expect before opening any patch
-- member. A stale expected ID masks even a proven duplicate.
def reason (v : View) (name id parseError : String) : String :=
  if !hexWord 64 id then "invalid expected ID"
  else if head name v.log != some id then "conflict" else parseError

theorem invalid_plan {input e} (bad : parsePatch input = .error e)
    (v : View) (name id : String) :
    v.patch name id (fun _ => EditCommand.snapshot.parse input) =
      .fail (reason v name id e) := by
  unfold View.patch View.expect reason
  split
  · rfl
  · split
    · rfl
    · simp only [EditCommand.parse,bad]
      rfl

theorem invalid_trace {input e dir t v} (bad : parsePatch input = .error e)
    (opened : Script.Runs (openView.run dir) t (.ok v)) (name id : String) :
    Script.Runs ((EditCommand.snapshot.plan name id input).run dir) t
      (.error (reason v name id e)) := by
  unfold EditCommand.plan
  rw [← List.append_nil t]
  apply Probe.then_run opened
  rw [invalid_plan bad]
  exact .done _

theorem invalid_delivery {input e dir t v name id extra result rest answer out code}
    (bad : parsePatch input = .error e)
    (opened : Script.Runs (openView.run dir) t (.ok v))
    (plan : Script.Runs ((EditCommand.snapshot.plan name id input).run dir) (t ++ extra) result)
    (finishRun : Script.Runs (Tig.finish dir result) rest answer)
    (attempt : Delivered answer out code) :
    extra = [] ∧ rest = [] ∧ code = status (reason v name id e) ∧
      ∃ r, out = [(⟨.write,2,line (utf8 (reason v name id e))⟩,r)] := by
  obtain ⟨empty,rfl⟩ := (invalid_trace bad opened name id).exhausted plan
  cases finishRun
  exact ⟨empty,rfl,attempt.error⟩

end Patch.Spec
end Tig
