import Flatten

-- Prove the byte masks for each range by kernel reduction on at most
-- 128 values. Reconstruct the Unicode scalar arithmetically.
namespace Tig.Encoding

set_option maxRecDepth 4096

private theorem ascii (n : Nat) (h : n ≤ 127) :
    (n.toUInt8 &&& 128) = 0 ∧ n.toUInt8.toUInt32.toNat = n := by
  have all : ∀ i : Fin 128, (i.val.toUInt8 &&& 128) = 0 ∧
      i.val.toUInt8.toUInt32.toNat = i.val := by decide
  exact all ⟨n,by omega⟩

private theorem tail (n : Nat) (h : n < 64) :
    ((n + 128).toUInt8 &&& 192) = 128 ∧ ((n + 128).toUInt8 &&& 63).toUInt32.toNat = n := by
  have all : ∀ i : Fin 64, ((i.val + 128).toUInt8 &&& 192) = 128 ∧
      ((i.val + 128).toUInt8 &&& 63).toUInt32.toNat = i.val := by decide
  exact all ⟨n,h⟩

private theorem two (n : Nat) (h : n < 32) :
    let b := (n + 192).toUInt8
    b &&& 128 ≠ 0 ∧ b &&& 224 = 192 ∧ (b &&& 31).toUInt32.toNat = n := by
  have all : ∀ i : Fin 32, let b := (i.val + 192).toUInt8
    b &&& 128 ≠ 0 ∧ b &&& 224 = 192 ∧ (b &&& 31).toUInt32.toNat = i.val := by decide
  exact all ⟨n,h⟩

private theorem three (n : Nat) (h : n < 16) :
    let b := (n + 224).toUInt8
    b &&& 128 ≠ 0 ∧ b &&& 224 ≠ 192 ∧ b &&& 240 = 224 ∧ (b &&& 15).toUInt32.toNat = n := by
  have all : ∀ i : Fin 16, let b := (i.val + 224).toUInt8
    b &&& 128 ≠ 0 ∧ b &&& 224 ≠ 192 ∧ b &&& 240 = 224 ∧ (b &&& 15).toUInt32.toNat = i.val := by decide
  exact all ⟨n,h⟩

private theorem four (n : Nat) (h : n < 8) :
    let b := (n + 240).toUInt8
    b &&& 128 ≠ 0 ∧ b &&& 224 ≠ 192 ∧ b &&& 240 ≠ 224 ∧ b &&& 248 = 240 ∧
      (b &&& 7).toUInt32.toNat = n := by
  have all : ∀ i : Fin 8, let b := (i.val + 240).toUInt8
    b &&& 128 ≠ 0 ∧ b &&& 224 ≠ 192 ∧ b &&& 240 ≠ 224 ∧ b &&& 248 = 240 ∧
      (b &&& 7).toUInt32.toNat = i.val := by decide
  exact all ⟨n,h⟩

private theorem join (x y n : Nat) (small : y < 2^n) (bound : x * 2^n < 2^32) :
    x <<< n % 2^32 ||| y = x * 2^n + y := by
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt bound,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt small]

private theorem at_index (xs : List UInt8) (i : Nat) :
    (ByteArray.mk xs.toArray)[i]? = xs[i]? := by
  simp [getElem?_def,ByteArray.size]
  split <;> rfl

private theorem pair {x y : UInt32} {n : Nat}
    (hi : x.toNat = n / 64 % 32) (lo : y.toNat = n % 64) (top : n ≤ 2047) :
    (x <<< 6 ||| y).toNat = n := by
  simp only [UInt32.toNat_or,UInt32.toNat_shiftLeft,hi,lo,UInt32.reduceToNat,Nat.reduceMod]
  rw [join _ _ _ (by omega) (by omega)]
  omega

private theorem triple {x y z : UInt32} {n : Nat}
    (hi : x.toNat = n / 4096 % 16) (mid : y.toNat = n / 64 % 64)
    (lo : z.toNat = n % 64) (top : n ≤ 65535) :
    (x <<< 12 ||| y <<< 6 ||| z).toNat = n := by
  simp only [UInt32.toNat_or,UInt32.toNat_shiftLeft,hi,mid,lo,UInt32.reduceToNat,Nat.reduceMod]
  rw [Nat.or_assoc,join _ _ 6 (by omega) (by omega),join _ _ 12 (by omega) (by omega)]
  omega

private theorem quad {w x y z : UInt32} {n : Nat}
    (hi : w.toNat = n / 262144 % 8) (upper : x.toNat = n / 4096 % 64)
    (mid : y.toNat = n / 64 % 64) (lo : z.toNat = n % 64) (top : n < 1114112) :
    (w <<< 18 ||| x <<< 12 ||| y <<< 6 ||| z).toNat = n := by
  simp only [UInt32.toNat_or,UInt32.toNat_shiftLeft,hi,upper,mid,lo,UInt32.reduceToNat,Nat.reduceMod,
    Nat.or_assoc]
  rw [join _ _ 6 (by omega) (by omega),join _ _ 12 (by omega) (by omega),join _ _ 18 (by omega) (by omega)]
  omega

private theorem guarded : (guard True : Option Unit) = some () := rfl

theorem character (c : Char) (before after : List UInt8) :
    String.utf8DecodeChar? ⟨(before ++ (String.utf8EncodeChar c ++ after)).toArray⟩
      before.length = some c := by
  have valid : c.val.toNat < 0xd800 ∨ 0xdfff < c.val.toNat ∧ c.val.toNat < 0x110000 := c.valid
  simp only [String.utf8EncodeChar]
  split
  · next h =>
    obtain ⟨mask,val⟩ := ascii _ h
    simp only [String.utf8DecodeChar?,at_index,List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self,List.cons_append,List.getElem?_cons_zero,Bind.bind,Option.bind,← Nat.toUInt8_eq,mask,beq_self_eq_true,↓reduceIte]
    exact congrArg some (Char.ext (UInt32.toNat_inj.mp val))
  · next big =>
    split
    · next small =>
      obtain ⟨neg,mask,x⟩ := two (c.val.toNat / 64 % 32) (by omega)
      obtain ⟨good,y⟩ := tail (c.val.toNat % 64) (by omega)
      simp only [String.utf8DecodeChar?,at_index,List.getElem?_append_right (Nat.le_refl _),
        List.getElem?_append_right (Nat.le_add_right before.length 1),
        Nat.sub_self,Nat.add_sub_cancel_left,List.cons_append,List.getElem?_cons_zero,List.getElem?_cons_succ,
        Bind.bind,Option.bind,← Nat.toUInt8_eq,beq_eq_false_iff_ne.mpr neg,mask,good,
        Bool.false_eq_true,beq_self_eq_true,↓reduceIte]
      have value := UInt32.toNat_inj.mp (pair x y small)
      have lo : 128 ≤ c.val := UInt32.le_iff_toNat_le.mpr (by simp; omega)
      have hi : c.val < 55296 := UInt32.lt_iff_toNat_lt.mpr (by simp; omega)
      simp only [value,lo,hi,guarded,↓reduceDIte]
    · next large =>
      split
      · next small =>
        obtain ⟨neg,no2,mask,x⟩ := three (c.val.toNat / 4096 % 16) (by omega)
        obtain ⟨good,y⟩ := tail (c.val.toNat / 64 % 64) (by omega)
        obtain ⟨last,z⟩ := tail (c.val.toNat % 64) (by omega)
        simp only [String.utf8DecodeChar?,at_index,List.getElem?_append_right (Nat.le_refl _),
          List.getElem?_append_right (Nat.le_add_right before.length 1),
          List.getElem?_append_right (Nat.le_add_right before.length 2),
          Nat.sub_self,Nat.add_sub_cancel_left,List.cons_append,List.getElem?_cons_zero,List.getElem?_cons_succ,
          Bind.bind,Option.bind,← Nat.toUInt8_eq,beq_eq_false_iff_ne.mpr neg,beq_eq_false_iff_ne.mpr no2,mask,good,last,Bool.true_and,
          Bool.false_eq_true,beq_self_eq_true,↓reduceIte]
        have value := UInt32.toNat_inj.mp (triple x y z small)
        have lo : 2048 ≤ c.val := UInt32.le_iff_toNat_le.mpr (by simp; omega)
        have hi : c.val < 55296 ∨ 57343 < c.val ∧ c.val < 1114112 := by
          simpa only [UInt32.lt_iff_toNat_lt,UInt32.reduceToNat] using valid
        simp only [value,lo,hi,guarded,↓reduceDIte]
      · next largest =>
        obtain ⟨neg,no2,no3,mask,w⟩ := four (c.val.toNat / 262144 % 8) (by omega)
        obtain ⟨upper,x⟩ := tail (c.val.toNat / 4096 % 64) (by omega)
        obtain ⟨good,y⟩ := tail (c.val.toNat / 64 % 64) (by omega)
        obtain ⟨last,z⟩ := tail (c.val.toNat % 64) (by omega)
        simp only [String.utf8DecodeChar?,at_index,List.getElem?_append_right (Nat.le_refl _),
          List.getElem?_append_right (Nat.le_add_right before.length 1),
          List.getElem?_append_right (Nat.le_add_right before.length 2),
          List.getElem?_append_right (Nat.le_add_right before.length 3),
          Nat.sub_self,Nat.add_sub_cancel_left,List.cons_append,List.getElem?_cons_zero,List.getElem?_cons_succ,
          Bind.bind,Option.bind,← Nat.toUInt8_eq,beq_eq_false_iff_ne.mpr neg,beq_eq_false_iff_ne.mpr no2,
          beq_eq_false_iff_ne.mpr no3,mask,upper,good,last,Bool.true_and,
          Bool.false_eq_true,beq_self_eq_true,↓reduceIte]
        have value := UInt32.toNat_inj.mp (quad w x y z (by omega))
        have range : 65536 ≤ c.val ∧ c.val < 1114112 := by
          simp only [UInt32.le_iff_toNat_le,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
          omega
        simp only [value,range,guarded,and_self,↓reduceDIte]

end Tig.Encoding
