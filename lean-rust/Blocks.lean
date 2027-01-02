import Init

namespace Tig

variable {σ : Type} (compress : σ → List UInt8 → σ)

-- Only inspect the next block. Repeatedly measuring the entire suffix
-- would make the executable quadratic in the message length.
def blocks (s : σ) (xs : List UInt8) : σ × List UInt8 :=
  if _h : (xs.take 64).length = 64 then
    blocks (compress s (xs.take 64)) (xs.drop 64)
  else (s, xs)
termination_by xs.length
decreasing_by simp at _h ⊢; omega

def pushByte (pending : σ × List UInt8) (byte : UInt8) : σ × List UInt8 :=
  let chunk := pending.2 ++ [byte]
  if chunk.length = 64 then (compress pending.1 chunk, []) else (pending.1, chunk)

private theorem accumulate (s : σ) (xs acc : List UInt8)
    (room : acc.length < 64) (fit : acc.length + xs.length ≤ 64) :
    xs.foldl (pushByte compress) (s, acc) =
      if acc.length + xs.length = 64 then (compress s (acc ++ xs), []) else (s, acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp [Nat.ne_of_lt room]
  | cons x xs ih =>
    cases xs with
    | nil => simp [pushByte]
    | cons y ys =>
      simp only [List.length_cons] at fit
      have less : (acc ++ [x]).length < 64 := by simp; omega
      rw [List.foldl_cons, pushByte, if_neg (Nat.ne_of_lt less), ih _ less (by simp; omega)]
      simp [Nat.add_comm, Nat.add_left_comm]

private theorem oneBlock (s : σ) (xs : List UInt8) (h : xs.length ≤ 64) :
    xs.foldl (pushByte compress) (s, []) =
      if xs.length = 64 then (compress s xs, []) else (s, xs) := by
  simpa using accumulate compress s xs [] (by decide) (by simpa)

theorem blocks_stream (s : σ) (xs : List UInt8) :
    blocks compress s xs = xs.foldl (pushByte compress) (s, []) := by
  rw [blocks]
  split
  · next h =>
    have full := oneBlock compress s (xs.take 64) (by omega)
    rw [if_pos h] at full
    rw [blocks_stream _ _, ← full, ← List.foldl_append, List.take_append_drop]
  · next h =>
    simp at h
    rw [oneBlock compress s xs (by omega), if_neg (by omega)]
termination_by xs.length
decreasing_by simp_all; omega

theorem blocks_remainder (s : σ) (xs : List UInt8) :
    (blocks compress s xs).2.length = xs.length % 64 := by
  rw [blocks]
  split
  · next h =>
    rw [blocks_remainder _ _, List.length_drop]
    simp at h
    omega
  · next h =>
    simp at h
    exact (Nat.mod_eq_of_lt (show xs.length < 64 by omega)).symm
termination_by xs.length
decreasing_by simp_all; omega

theorem blocks_aligned (s : σ) (xs : List UInt8) (h : xs.length % 64 = 0) :
    (blocks compress s xs).2 = [] := by
  exact List.eq_nil_of_length_eq_zero ((blocks_remainder compress s xs).trans h)

end Tig
