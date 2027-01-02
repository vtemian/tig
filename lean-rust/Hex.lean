import Span

namespace Tig.Packed

private def digit (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)

private def valid (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f')

-- A non-ASCII scalar cannot pass the character predicate. Count
-- codepoints and bytes separately so that it cannot hide in a frame.
private theorem ascii (xs : List Char) :
    let bytes := xs.flatMap String.utf8EncodeChar
    xs.length ≤ bytes.length ∧
      (xs.all valid = true ↔ bytes.length = xs.length ∧ bytes.all digit = true) := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    have char : valid c = true ↔ (48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57) ∨
        (97 ≤ c.val.toNat ∧ c.val.toNat ≤ 102) := by
      change ((c.val ≥ 48 && c.val ≤ 57) || ((97 : UInt32) ≤ c.val && c.val ≤ 102)) = true ↔ _
      simp [UInt32.le_iff_toNat_le,ge_iff_le]
    simp only [List.flatMap_cons,List.length_cons,List.length_append,List.all_cons,
      Bool.and_eq_true,char,ih.2]
    have bound := ih.1
    generalize xs.flatMap String.utf8EncodeChar = tail at bound ⊢
    simp only [String.utf8EncodeChar]
    split
    · next small =>
      have below : c.val.toNat < 256 := by omega
      simp only [List.length_cons,List.length_nil,List.cons_append,List.nil_append,
        List.all_cons,Bool.and_eq_true]
      have eq : digit (UInt8.ofNat c.val.toNat) = true ↔
          (48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57) ∨ (97 ≤ c.val.toNat ∧ c.val.toNat ≤ 102) := by
        simp [digit,UInt8.le_iff_toNat_le,Nat.mod_eq_of_lt below]
      rw [eq]
      grind
    · split
      · simp only [List.length_cons,List.length_nil]; omega
      · split <;> simp only [List.length_cons,List.length_nil] <;> omega

private def checkBytes (a : ByteArray) (i stop : USize) (endAt : stop.toNat = a.size) : Bool :=
  if h : i < stop then
    have more := USize.lt_iff_toNat_lt.mp h
    digit (a.uget i (by omega)) && checkBytes a (i+1) stop endAt
  else true
termination_by a.size - i.toNat
decreasing_by
  have n : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt_32 (by decide)
  have small : stop.toNat < USize.size := stop.toFin.isLt
  rw [USize.toNat_add,n,Nat.mod_eq_of_lt (by change i.toNat + 1 < USize.size; omega)]
  omega

private theorem check_exact (a : ByteArray) (i stop : USize) (endAt : stop.toNat = a.size) :
    checkBytes a i stop endAt = (suffix a i.toNat).all digit := by
  rw [checkBytes]
  split
  · next h =>
    have more := USize.lt_iff_toNat_lt.mp h
    have step : (i+1).toNat = i.toNat+1 := by
      rw [USize.toNat_add]
      have small : stop.toNat < USize.size := stop.toFin.isLt
      rw [show (1 : USize).toNat = 1 from USize.toNat_ofNat_of_lt_32 (by decide)]
      exact Nat.mod_eq_of_lt (by change i.toNat + 1 < USize.size; omega)
    rw [next (show i.toNat < a.size by omega),List.all_cons,check_exact,step]
    rfl
  · next h =>
    have past : a.size ≤ i.toNat := by rw [← endAt]; exact Nat.le_of_not_gt (mt USize.lt_iff_toNat_lt.mpr h)
    simp [suffix,List.drop_eq_nil_of_le (by simpa using past : (unpack a).length ≤ i.toNat)]
termination_by a.size - i.toNat
decreasing_by rw [step]; omega

def hex (n : Nat) (s : String) : Bool :=
  if h : s.toUTF8.size < USize.size then
    s.length == n && s.toUTF8.size == s.length &&
      checkBytes s.toUTF8 0 (USize.ofNat s.toUTF8.size) (USize.toNat_ofNat_of_lt' h)
  else s.length == n && s.toList.all valid

@[csimp] theorem compiled_hex : hexWord = hex := by
  funext n s
  unfold hex
  split
  · rw [check_exact,USize.toNat_zero,suffix,List.drop_zero,← length]
    apply Bool.eq_iff_iff.mpr
    change (s.data.length == n && s.data.all valid) = true ↔ _
    simp only [Bool.and_eq_true,(ascii s.data).2,beq_iff_eq,and_assoc]
    rfl
  · rfl

#guard hex 3 "0f9" && hex 0 ""
#guard !hex 2 "0f9" && !hex 1 "F" && !hex 2 "ffλ" && !hex 1 "ａ"

end Tig.Packed
