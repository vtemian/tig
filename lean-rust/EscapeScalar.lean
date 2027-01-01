import Lean
import Patch
import Utf8Inverse

namespace Tig.Patch.Spec

-- Pin the private parser definitions without changing the shipped
-- module. These terms name constants. The kernel checks their type
-- and definitional equality with the equations below.
local elab "parserDigit" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Patch `Tig.Patch.digit)
local elab "parserQuad" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Patch `Tig.Patch.quad)
local elab "parserUnicode" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Patch `Tig.Patch.unicode)
local elab "parserScan" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Patch `Tig.Patch.scan)
local elab "parserEscape" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Patch `Tig.Patch.escape)

noncomputable abbrev parsed : Bytes → Option (Bytes × Bytes) := parserUnicode

def hexDigit (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 65 ≤ b && b ≤ 70 then some (b.toNat - 55)
  else if 97 ≤ b && b ≤ 102 then some (b.toNat - 87)
  else none

def unit (xs : Bytes) : Option (Nat × Bytes) := do
  let a :: b :: c :: d :: rest := xs | none
  let n := (((← hexDigit a) * 16 + (← hexDigit b)) * 16 + (← hexDigit c)) * 16 + (← hexDigit d)
  return (n, rest)

theorem parser_steps (xs : Bytes) : parserDigit = hexDigit ∧ parserQuad = unit ∧
    parserEscape (117 :: xs) = parsed xs := ⟨rfl,rfl,rfl⟩

private theorem digit_size {b n} (ok : hexDigit b = some n) : n < 16 := by
  simp only [hexDigit,Bool.and_eq_true,decide_eq_true_eq,UInt8.le_iff_toNat_le,
    UInt8.reduceToNat] at ok
  split at ok
  · cases ok; omega
  split at ok
  · cases ok; omega
  split at ok
  · cases ok; omega
  contradiction

theorem unit_size {xs n r} (ok : unit xs = some (n,r)) :
    n < 65536 ∧ xs.length = r.length + 4 := by
  obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ := xs <;> try contradiction
  simp only [unit,Bind.bind] at ok
  rw [Option.bind_eq_some_iff] at ok
  obtain ⟨i,hi,rest⟩ := ok
  obtain ⟨j,hj,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨k,hk,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨l,hl,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  have := digit_size hi
  have := digit_size hj
  have := digit_size hk
  have := digit_size hl
  exact ⟨by omega,rfl⟩

def scalar (xs : Bytes) : Option (Nat × Bytes) := do
  let (hi, rest) ← unit xs
  if 55296 ≤ hi && hi ≤ 56319 then
    let 92 :: 117 :: more := rest | none
    let (lo, tail) ← unit more
    guard (56320 ≤ lo && lo ≤ 57343)
    return (65536 + (hi - 55296) * 1024 + (lo - 56320), tail)
  guard (hi < 56320 || 57343 < hi)
  return (hi,rest)

def emitScalar (p : Nat × Bytes) := (utf8 (String.singleton (Char.ofNat p.1)),p.2)

theorem decoded (xs : Bytes) : parsed xs = (scalar xs).map emitScalar := by
  have eq : parsed xs = (do
      let (hi, rest) ← unit xs
      if 55296 ≤ hi && hi ≤ 56319 then
        let 92 :: 117 :: more := rest | none
        let (lo, tail) ← unit more
        guard (56320 ≤ lo && lo ≤ 57343)
        return emitScalar (65536 + (hi - 55296) * 1024 + (lo - 56320),tail)
      guard (hi < 56320 || 57343 < hi)
      return emitScalar (hi,rest)) := rfl
  rw [eq,scalar]
  cases unit xs with
  | none => rfl
  | some p =>
    obtain ⟨hi,rest⟩ := p
    simp only [Bind.bind,Option.bind_some]
    split
    · split
      · next more _ =>
        cases unit more with
        | none => rfl
        | some p =>
          obtain ⟨lo,tail⟩ := p
          simp only [Option.bind_some]
          cases (guard (56320 ≤ lo && lo ≤ 57343) : Option Unit) <;> rfl
      · rfl
    · cases (guard (hi < 56320 || 57343 < hi) : Option Unit) <;> rfl

theorem scalar_size {xs n r} (ok : scalar xs = some (n,r)) :
    n.isValidChar ∧ (xs.length = r.length + 4 ∨ xs.length = r.length + 10) := by
  unfold scalar at ok
  obtain ⟨⟨hi,rest⟩,high,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨bound,size⟩ := unit_size high
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  split at ok
  · next range =>
    split at ok
    · next more _ =>
      obtain ⟨⟨lo,tail⟩,low,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,len⟩ := unit_size low
      by_cases good : 56320 ≤ lo ∧ lo ≤ 57343
      · simp [guard,good] at ok
        obtain ⟨rfl,rfl⟩ := ok
        simp only [List.length_cons] at size
        exact ⟨.inr ⟨by omega,by omega⟩,.inr (by omega)⟩
      · simp [guard,good] at ok; cases ok
    · contradiction
  · next no =>
    by_cases valid : hi < 56320 ∨ 57343 < hi
    · simp [guard,valid] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨by unfold Nat.isValidChar; omega,.inl size⟩
    · simp [guard,valid] at ok; cases ok

theorem scalar_value {xs n r} (ok : scalar xs = some (n,r)) :
    (Char.ofNat n).val.toNat = n := by
  rw [Char.ofNat,dif_pos (scalar_size ok).1]
  rfl

theorem unicode (xs : Bytes) :
    (scalar xs = none ∧ parsed xs = none ∧
      ∀ edits fuel, member edits (34::92::117::xs) (fuel+1) = .error "invalid JSON patch") ∨
    ∃ n r, scalar xs = some (n,r) ∧ r.length < xs.length ∧ (Char.ofNat n).val.toNat = n ∧
      parsed xs = some (utf8 (String.singleton (Char.ofNat n)),r) := by
  cases h : scalar xs with
  | none =>
    have bad : parsed xs = none := by rw [decoded,h]; rfl
    refine .inl ⟨rfl,bad,?_⟩
    intro edits fuel
    have failed : quoted (34::92::117::xs) (fuel+1) = none := by
      change ((parsed xs).bind (fun p => parserScan p.2 (p.1.reverse ++ []) fuel)) = none
      rw [bad]; rfl
    simp [member,failed]; rfl
  | some p =>
    obtain ⟨n,r⟩ := p
    have size := (scalar_size h).2
    exact .inr ⟨n,r,rfl,by omega,scalar_value h,by rw [decoded,h]; rfl⟩

end Tig.Patch.Spec
