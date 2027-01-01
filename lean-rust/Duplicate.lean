import PatchErrors

namespace Tig.Patch.Spec

-- Stop at the first key already present. Earlier members must be
-- complete and comma-terminated. Do not look at the duplicate's value.
inductive Repeated : Edits → Bytes → Nat → Prop where
  | here {edits : Edits} {data n key rest} :
    quoted data (n+1) = some (key,rest) → edits.contains key = true →
    Repeated edits data (n+1)
  | comma {edits data next more n} :
    member edits data (n+1) = .ok (next,44::more) → Repeated next (skip more) n →
    Repeated edits data (n+1)

private theorem distinct {α} : (Except.error "invalid JSON patch" : Result α) ≠
    .error "duplicate patch key" :=
  fun eq => (by decide : "invalid JSON patch" ≠ "duplicate patch key") (Except.error.inj eq)

private theorem finished {edits data} : finish edits data ≠ .error "duplicate patch key" := by
  change (if (skip data).isEmpty then .ok edits else .error "invalid JSON patch" : Result Edits) ≠ _
  split
  · intro h; contradiction
  · exact distinct

theorem member_duplicate {edits data n} :
    member edits data n = .error "duplicate patch key" ↔
      ∃ key rest, quoted data n = some (key,rest) ∧ edits.contains key = true := by
  constructor
  · intro bad
    unfold member at bad
    split at bad
    · next key rest read =>
      by_cases seen : edits.contains key = true
      · exact ⟨_,_,read,seen⟩
      · simp only [if_neg seen] at bad
        repeat' split at bad
        all_goals first | exact False.elim (distinct bad) | contradiction
    · exact False.elim (distinct bad)
  · rintro ⟨_,_,read,seen⟩
    exact duplicate_first read seen

private theorem next_step {edits data n} :
    loop edits data (n+1) = (do
      let (next, rest) ← member edits data (n+1)
      match rest with
      | 125 :: more => finish next more
      | 44 :: more => loop next (skip more) n
      | _ => throw "invalid JSON patch" : Result Edits) := rfl

theorem repeated_iff {edits data n} :
    loop edits data n = .error "duplicate patch key" ↔ Repeated edits data n := by
  constructor
  · intro bad
    induction n generalizing edits data with
    | zero => exact False.elim (distinct bad)
    | succ n ih =>
      rw [next_step] at bad
      cases h : member edits data (n+1) with
      | error e =>
        rw [h] at bad
        cases bad
        obtain ⟨_,_,read,seen⟩ := member_duplicate.mp h
        exact .here read seen
      | ok pair =>
        rcases pair with ⟨next,rest⟩
        simp only [h,Bind.bind,Except.bind] at bad
        split at bad
        · exact False.elim (finished bad)
        · exact .comma h (ih bad)
        · exact False.elim (distinct bad)
  · intro seen
    induction seen with
    | here read hit => rw [next_step,duplicate_first read hit]; rfl
    | comma good _ ih =>
      rw [next_step,good]
      exact ih

def Duplicate (raw : Bytes) :=
  match skip raw with
  | 123 :: more =>
    match skip more with
    | 125 :: _ => False
    | rest => Repeated {} rest rest.length
  | _ => False

theorem duplicate_iff (raw : Bytes) :
    parsePatch raw = .error "duplicate patch key" ↔ Duplicate raw := by
  have parseError : parsePatch raw = .error "duplicate patch key" ↔
      parse raw = .error "duplicate patch key" := by
    unfold parsePatch
    cases parse raw <;> simp
  rw [parseError]
  change ((match skip raw with
    | 123 :: more =>
      match skip more with
      | 125 :: rest => finish {} rest
      | rest => loop {} rest rest.length
    | _ => .error "invalid JSON patch" : Result Edits) = _ ↔ _)
  unfold Duplicate
  split
  · split
    · exact iff_false_intro finished
    · exact repeated_iff
  · exact iff_false_intro distinct

end Tig.Patch.Spec
