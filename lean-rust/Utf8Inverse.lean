import Utf8Loop
import Unicode

namespace Tig.Encoding
set_option maxRecDepth 4096

-- Look at one byte at a time. Each accepted tag determines the
-- exact payload range and reconstructs the original byte.
private abbrev Payload (b : UInt8) (mask : UInt8) (tag bound : Nat) :=
  let n := (b &&& mask).toUInt32.toNat
  n < bound ∧ (n + tag).toUInt8 = b

private theorem pieces (b : UInt8) :
    (b &&& 128 = 0 → b.toUInt32.toNat ≤ 127 ∧ b.toUInt32.toNat.toUInt8 = b) ∧
    (b &&& 224 = 192 → Payload b 31 192 32) ∧
    (b &&& 240 = 224 → Payload b 15 224 16) ∧
    (b &&& 248 = 240 → Payload b 7 240 8) ∧
    (b &&& 192 = 128 → Payload b 63 128 64) := by
  have check : ∀ i : Fin 256, let x := i.val.toUInt8
      (x &&& 128 = 0 → x.toUInt32.toNat ≤ 127 ∧ x.toUInt32.toNat.toUInt8 = x) ∧
      (x &&& 224 = 192 → Payload x 31 192 32) ∧
      (x &&& 240 = 224 → Payload x 15 224 16) ∧
      (x &&& 248 = 240 → Payload x 7 240 8) ∧
      (x &&& 192 = 128 → Payload x 63 128 64) := by decide
  simpa using check ⟨b.toNat,b.toNat_lt⟩

private theorem combine (x y n : Nat) (small : y < 2^n) (bound : x * 2^n < 2^32) :
    x <<< n % 2^32 ||| y = x * 2^n + y := by
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt bound,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt small]

private theorem single_byte (x : UInt8) (h : x &&& 128 = 0) (c : Char)
    (value : c.val = x.toUInt32) : String.utf8EncodeChar c = [x] := by
  obtain ⟨small,same⟩ := (pieces x).1 h
  simp only [String.utf8EncodeChar,value,if_pos small,← Nat.toUInt8_eq,same]

private theorem two_bytes (x y : UInt8) (hi : x &&& 224 = 192) (lo : y &&& 192 = 128)
    (c : Char) (large : 128 ≤ c.val)
    (value : c.val = (x &&& 31).toUInt32 <<< 6 ||| (y &&& 63).toUInt32) :
    String.utf8EncodeChar c = [x,y] := by
  obtain ⟨hx,ex⟩ := (pieces x).2.1 hi
  obtain ⟨hy,ey⟩ := (pieces y).2.2.2.2 lo
  have sum := congrArg UInt32.toNat value
  simp only [UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt32.reduceToNat,Nat.reduceMod] at sum
  simp only [UInt32.le_iff_toNat_le,UInt32.reduceToNat] at large
  rw [combine _ _ 6 (by omega) (by omega)] at sum
  rw [String.utf8EncodeChar,if_neg (by omega),if_pos (by omega)]
  simp only [← Nat.toUInt8_eq,List.cons.injEq,and_true]
  exact ⟨Eq.trans (congrArg Nat.toUInt8 (by omega)) ex,Eq.trans (congrArg Nat.toUInt8 (by omega)) ey⟩

private theorem three_bytes (x y z : UInt8) (hi : x &&& 240 = 224)
    (mid : y &&& 192 = 128) (lo : z &&& 192 = 128) (c : Char) (large : 2048 ≤ c.val)
    (value : c.val = (x &&& 15).toUInt32 <<< 12 ||| (y &&& 63).toUInt32 <<< 6 |||
      (z &&& 63).toUInt32) : String.utf8EncodeChar c = [x,y,z] := by
  obtain ⟨hx,ex⟩ := (pieces x).2.2.1 hi
  obtain ⟨hy,ey⟩ := (pieces y).2.2.2.2 mid
  obtain ⟨hz,ez⟩ := (pieces z).2.2.2.2 lo
  have sum := congrArg UInt32.toNat value
  simp only [UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt32.reduceToNat,Nat.reduceMod,Nat.or_assoc] at sum
  simp only [UInt32.le_iff_toNat_le,UInt32.reduceToNat] at large
  rw [combine _ _ 6 (by omega) (by omega),combine _ _ 12 (by omega) (by omega)] at sum
  rw [String.utf8EncodeChar,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  simp only [← Nat.toUInt8_eq,List.cons.injEq,and_true]
  exact ⟨Eq.trans (congrArg Nat.toUInt8 (by omega)) ex,Eq.trans (congrArg Nat.toUInt8 (by omega)) ey,
    Eq.trans (congrArg Nat.toUInt8 (by omega)) ez⟩

private theorem four_bytes (w x y z : UInt8) (hi : w &&& 248 = 240)
    (a : x &&& 192 = 128) (b : y &&& 192 = 128) (d : z &&& 192 = 128)
    (c : Char) (large : 65536 ≤ c.val)
    (value : c.val = (w &&& 7).toUInt32 <<< 18 ||| (x &&& 63).toUInt32 <<< 12 |||
      (y &&& 63).toUInt32 <<< 6 ||| (z &&& 63).toUInt32) :
    String.utf8EncodeChar c = [w,x,y,z] := by
  obtain ⟨hw,ew⟩ := (pieces w).2.2.2.1 hi
  obtain ⟨hx,ex⟩ := (pieces x).2.2.2.2 a
  obtain ⟨hy,ey⟩ := (pieces y).2.2.2.2 b
  obtain ⟨hz,ez⟩ := (pieces z).2.2.2.2 d
  have sum := congrArg UInt32.toNat value
  simp only [UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt32.reduceToNat,Nat.reduceMod,Nat.or_assoc] at sum
  simp only [UInt32.le_iff_toNat_le,UInt32.reduceToNat] at large
  rw [combine _ _ 6 (by omega) (by omega),combine _ _ 12 (by omega) (by omega),
    combine _ _ 18 (by omega) (by omega)] at sum
  rw [String.utf8EncodeChar,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp only [← Nat.toUInt8_eq,List.cons.injEq,and_true]
  exact ⟨Eq.trans (congrArg Nat.toUInt8 (by omega)) ew,Eq.trans (congrArg Nat.toUInt8 (by omega)) ex,
    Eq.trans (congrArg Nat.toUInt8 (by omega)) ey,Eq.trans (congrArg Nat.toUInt8 (by omega)) ez⟩

private theorem guarded (p : Prop) [Decidable p] :
    (guard p : Option Unit) = if p then some () else none := by
  by_cases ok : p <;> simp [guard,ok] <;> rfl

private theorem at_index (xs : List UInt8) (i : Nat) :
    (ByteArray.mk xs.toArray)[i]? = xs[i]? := by
  simp [getElem?_def,ByteArray.size]
  split <;> rfl

set_option maxHeartbeats 800000 in
theorem consumed (pre xs : List UInt8) (c : Char)
    (ok : String.utf8DecodeChar? ⟨(pre ++ xs).toArray⟩ pre.length = some c) :
    ∃ tail, xs = String.utf8EncodeChar c ++ tail := by
  simp only [String.utf8DecodeChar?,at_index,List.getElem?_append_right (Nat.le_refl _),
    List.getElem?_append_right (Nat.le_add_right pre.length 1),
    List.getElem?_append_right (Nat.le_add_right pre.length 2),
    List.getElem?_append_right (Nat.le_add_right pre.length 3),
    Nat.sub_self,Nat.add_sub_cancel_left] at ok
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Bind.bind,Option.bind_some] at ok
    split at ok
    · next ascii =>
      cases ok
      exact ⟨xs,by rw [single_byte x (eq_of_beq ascii) _ rfl]; rfl⟩
    split at ok
    · next two =>
      cases xs with
      | nil => contradiction
      | cons y ys =>
        simp only [List.getElem?_cons_zero,guarded,beq_iff_eq,Option.bind_some] at ok
        split at ok
        · next lo =>
          simp only [Option.bind_some] at ok
          split at ok
          · next enough =>
            simp only [Option.bind_some] at ok
            split at ok
            · cases ok
              exact ⟨ys,by rw [two_bytes x y (eq_of_beq two) lo _ enough rfl]; rfl⟩
            · contradiction
          · contradiction
        · contradiction
    split at ok
    · next three =>
      cases xs with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | nil => contradiction
        | cons z zs =>
          simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,guarded,
            Bool.and_eq_true,beq_iff_eq,Option.bind_some] at ok
          split at ok
          · next tails =>
            simp only [Option.bind_some] at ok
            split at ok
            · next enough =>
              simp only [Option.bind_some] at ok
              split at ok
              · cases ok
                exact ⟨zs,by rw [three_bytes x y z (eq_of_beq three) tails.1 tails.2 _ enough rfl]; rfl⟩
              · contradiction
            · contradiction
          · contradiction
    split at ok
    · next four =>
      cases xs with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | nil => contradiction
        | cons z zs =>
          cases zs with
          | nil => contradiction
          | cons w ws =>
            simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,guarded,
              Bool.and_eq_true,beq_iff_eq,Option.bind_some] at ok
            split at ok
            · next tails =>
              simp only [Option.bind_some] at ok
              split at ok
              · next enough =>
                cases ok
                exact ⟨ws,by rw [four_bytes x y z w (eq_of_beq four) tails.1.1 tails.1.2 tails.2 _
                  enough.1 rfl]; rfl⟩
              · contradiction
            · contradiction
    · contradiction

theorem canonical {xs : Bytes} {s : String} : string? xs = some s ↔ utf8 s = xs :=
  ⟨spelling consumed xs s,fun h => h ▸ decoded_utf8 s⟩

theorem invalid {xs : Bytes} : string? xs = none ↔ ¬ ∃ s, utf8 s = xs := by
  simp only [← canonical]
  cases string? xs <;> simp

end Tig.Encoding
