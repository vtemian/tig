import Stream
import Hex

namespace Tig.Packed

-- Pull one field, stopping at the first missing byte. Do not preallocate
-- based on an untrusted 64-bit length, or walk the entire remainder.
private def pull (a : ByteArray) (xs : Bytes) : Nat → Option (ByteArray × Bytes)
  | 0 => some (a,xs)
  | n+1 =>
    match xs with
    | [] => none
    | b::tail => pull (a.push b) tail n

private theorem pull_exact (a : ByteArray) (xs : Bytes) (n : Nat) :
    pull a xs n = if n ≤ xs.length then some (pack (unpack a ++ xs.take n),xs.drop n)
      else none := by
  induction n generalizing a xs with
  | zero => simp [pull]
  | succ n ih =>
    cases xs with
    | nil => simp [pull]
    | cons b tail =>
      have step : unpack (a.push b) = unpack a ++ [b] := by
        cases a; simp [unpack,ByteArray.push]
      simp [pull,ih,step]

def same (a b : ByteArray) : Bool :=
  if a.size == b.size && matchesAt a 0 b then true
  else decide (a = b)

theorem same_exact (a b : ByteArray) :
    same a b = decide (unpack a = unpack b) := by
  unfold same
  split
  · next hit =>
    obtain ⟨len,yes⟩ := Bool.and_eq_true_iff.mp hit
    have eq := matched yes
    rw [Nat.zero_add,← beq_iff_eq.mp len] at eq
    simpa [suffix,List.drop_eq_nil_of_le] using eq
  · have inj : Function.Injective unpack := fun _ _ h => by
      simpa only [pack_unpack] using congrArg pack h
    simp [inj.eq_iff]

def fieldText (xs : Bytes) : Result (String × Bytes) :=
  let word := xs.take 8
  if word.length != 8 then .error "truncated field" else
    match pull ByteArray.empty (xs.drop 8) (number word) with
    | none => .error "truncated field"
    | some (a,tail) =>
      match String.fromUTF8? a with
      | none => .error "invalid UTF-8"
      | some s =>
        if same s.toUTF8 a then .ok (s,tail) else .error "invalid UTF-8"

@[csimp] theorem compiled_text : text = fieldText := by
  funext xs
  have empty : unpack ByteArray.empty = [] := rfl
  unfold fieldText text splitField
  simp only [pull_exact,empty,List.nil_append,List.length_take]
  generalize number (xs.take 8) = n
  generalize xs.drop 8 = body
  have decode (bs : Bytes) : String.fromUTF8? (pack bs) = string? bs := rfl
  by_cases width : min 8 xs.length = 8
  · by_cases size : n ≤ body.length
    · simp [width,size,Nat.min_eq_left size,decode]
      cases valid : string? (body.take n) with
      | none => rfl
      | some s =>
        simp only [same_exact,unpack_pack,decide_eq_true_eq]
        rfl
    · have short := Nat.lt_of_not_ge size
      have ne : min n body.length ≠ n := by omega
      simp [width,size,ne]
  · simp [width]

-- Stream frames into one growing buffer. The pure format remains the
-- specification for every caller and for the file installation proofs.
theorem joined (a b : ByteArray) : unpack (a ++ b) = unpack a ++ unpack b := by
  change unpack (ByteArray.append a b) = _
  cases a; cases b
  simp [unpack,ByteArray.append,ByteArray.copySlice,ByteArray.size]

def emit (a : ByteArray) (s : String) : ByteArray :=
  a ++ pack (little 8 s.toUTF8.size) ++ s.toUTF8

theorem emit_exact (a : ByteArray) (s : String) :
    unpack (emit a s) = unpack a ++ frame s := by
  change _ = unpack a ++ (little 8 (unpack s.toUTF8).length ++ unpack s.toUTF8)
  rw [length,emit,joined,joined,unpack_pack,List.append_assoc]

def duo (k v : String) := emit (emit ByteArray.empty k) v

theorem duo_exact (k v : String) : unpack (duo k v) = frame k ++ frame v := by
  rw [duo,emit_exact,emit_exact]
  rfl

end Tig.Packed
