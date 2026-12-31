import Patch

namespace Tig
namespace Patch.Spec

private theorem member_error {edits data n e} (bad : member edits data n = .error e) :
    e = "invalid JSON patch" ∨ e = "duplicate patch key" := by
  unfold member at bad
  repeat' split at bad
  all_goals cases bad <;> first | exact .inl rfl | exact .inr rfl

private theorem finish_error {edits data e} (bad : finish edits data = .error e) :
    e = "invalid JSON patch" := by
  change (if (skip data).isEmpty then .ok edits else .error "invalid JSON patch" : Result Edits) = _ at bad
  split at bad <;> cases bad
  rfl

private theorem members_error {edits data n e} (bad : loop edits data n = .error e) :
    e = "invalid JSON patch" ∨ e = "duplicate patch key" := by
  induction n generalizing edits data with
  | zero => cases bad; exact .inl rfl
  | succ n ih =>
    change (do
      let (next, rest) ← member edits data (n+1)
      match rest with
      | 125 :: more => finish next more
      | 44 :: more => loop next (skip more) n
      | _ => throw "invalid JSON patch" : Result Edits) = _ at bad
    cases hit : member edits data (n+1) with
    | error err =>
      rw [hit] at bad
      cases bad
      exact member_error hit
    | ok pair =>
      rcases pair with ⟨next,rest⟩
      simp only [hit,Bind.bind,Except.bind] at bad
      split at bad
      · exact .inl (finish_error bad)
      · exact ih bad
      · cases bad; exact .inl rfl

end Patch.Spec

-- The only two diagnostics produced by the recursive parser, for any
-- byte string and including errors before the end of the input.
theorem patch_error {data e} (bad : parsePatch data = .error e) :
    e = "invalid JSON patch" ∨ e = "duplicate patch key" := by
  unfold parsePatch at bad
  split at bad
  · next err parsed =>
    cases bad
    unfold Patch.parse at parsed
    split at parsed
    · split at parsed
      · exact .inl (Patch.Spec.finish_error parsed)
      · exact Patch.Spec.members_error parsed
    · cases parsed; exact .inl rfl
  · contradiction

end Tig
