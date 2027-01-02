import Std.Data.TreeMap.Lemmas
import Objects

namespace Tig

abbrev Patch := List (String × Option Bytes)
namespace Patch

abbrev Edits := Std.TreeMap String (Option Bytes)
private def invalid := "invalid JSON patch"

private def spaces (xs : Bytes) :=
  xs.dropWhile (fun x => x == 9 || x == 10 || x == 13 || x == 32)

private def digit (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 65 ≤ b && b ≤ 70 then some (b.toNat - 55)
  else if 97 ≤ b && b ≤ 102 then some (b.toNat - 87)
  else none

private def quad (xs : Bytes) : Option (Nat × Bytes) := do
  let a :: b :: c :: d :: rest := xs | none
  let n := (((← digit a) * 16 + (← digit b)) * 16 + (← digit c)) * 16 + (← digit d)
  return (n, rest)

private def unicode (xs : Bytes) : Option (Bytes × Bytes) := do
  let (hi, rest) ← quad xs
  if 0xd800 ≤ hi && hi ≤ 0xdbff then
    let 92 :: 117 :: more := rest | none
    let (lo, tail) ← quad more
    guard (0xdc00 ≤ lo && lo ≤ 0xdfff)
    let n := 65536 + (hi - 0xd800) * 1024 + (lo - 0xdc00)
    return (utf8 (String.singleton (Char.ofNat n)), tail)
  guard (hi < 0xdc00 || 0xdfff < hi)
  return (utf8 (String.singleton (Char.ofNat hi)), rest)

private def escape : Bytes → Option (Bytes × Bytes)
  | 117 :: xs => unicode xs
  | 98 :: xs => some ([8], xs)
  | 102 :: xs => some ([12], xs)
  | 110 :: xs => some ([10], xs)
  | 114 :: xs => some ([13], xs)
  | 116 :: xs => some ([9], xs)
  | b :: xs => if b == 34 || b == 47 || b == 92 then some ([b], xs) else none
  | [] => none

-- Decode only the current token. A later invalid byte cannot mask a duplicate.
private def scan (xs acc : Bytes) : Nat → Option (String × Bytes)
  | 0 => none
  | n+1 =>
    match xs with
    | [] => none
    | 34 :: rest => (string? acc.reverse).map (·, rest)
    | 92 :: rest => do
      let (decoded, tail) ← escape rest
      scan tail (decoded.reverse ++ acc) n
    | b :: rest => if b < 32 then none else scan rest (b :: acc) n

def quoted (xs : Bytes) (fuel : Nat) : Option (String × Bytes) :=
  match xs with
  | 34 :: rest => scan rest [] fuel
  | _ => none

private def value (xs : Bytes) (fuel : Nat) : Option (Option Bytes × Bytes) :=
  match xs with
  | 110 :: 117 :: 108 :: 108 :: rest => some (none, rest)
  | _ => (quoted xs fuel).map fun (s,rest) => (some (utf8 s), rest)

def member (edits : Edits) (xs : Bytes) (fuel : Nat) : Result (Edits × Bytes) := do
  let some (key, tail) := quoted xs fuel | throw invalid
  if edits.contains key then throw "duplicate patch key"
  let 58 :: rest := spaces tail | throw invalid
  let some (v, more) := value (spaces rest) fuel | throw invalid
  return (edits.insert key v, spaces more)

theorem duplicate_first {edits : Edits} {xs tail : Bytes} {n : Nat} {key : String}
    (read : quoted xs n = some (key,tail)) (seen : edits.contains key = true) :
    member edits xs n = .error "duplicate patch key" := by
  simp [member, read, seen]
  rfl

private def finishObject (edits : Edits) (rest : Bytes) : Result Edits :=
  if (spaces rest).isEmpty then .ok edits else .error invalid

-- Every member and every string step consumes at least one byte.
private def members (edits : Edits) (xs : Bytes) : Nat → Result Edits
  | 0 => .error invalid
  | n+1 => do
    let (next, rest) ← member edits xs (n+1)
    match rest with
    | 125 :: more => finishObject next more
    | 44 :: more => members next (spaces more) n
    | _ => throw invalid

def parse (xs : Bytes) : Result Edits :=
  match spaces xs with
  | 123 :: more =>
    match spaces more with
    | 125 :: rest => finishObject {} rest
    | rest => members {} rest rest.length
  | _ => .error invalid

end Patch

def parsePatch (data : Bytes) : Result Patch :=
  match Patch.parse data with
  | .error e => .error e
  | .ok edits => .ok edits.toList

theorem patch_sorted {data : Bytes} {p : Patch} (ok : parsePatch data = .ok p) :
    p.Pairwise (fun a b => compare a.1 b.1 = .lt) ∧ (p.map Prod.fst).Nodup := by
  unfold parsePatch at ok
  split at ok
  · contradiction
  · next edits _ =>
    cases ok
    rw [Std.TreeMap.map_fst_toList_eq_keys]
    exact ⟨edits.ordered_keys_toList, edits.nodup_keys⟩

private def patchTest (xs : Bytes) : String ⊕ Patch :=
  match parsePatch xs with
  | .ok p => .inr p
  | .error e => .inl e

#guard patchTest (utf8 " \t{ }\r\n") == .inr []
#guard patchTest (utf8 r#"{"z":null,"x":"\ud83c\uDF31\u0000","a":""}"#) ==
  .inr [("a", some []), ("x", some (utf8 "🌱" ++ [0])), ("z", none)]
#guard patchTest (utf8 r#"{"x":"\/\b\f\n\r\t\"\\"}"#) ==
  .inr [("x", some [47,8,12,10,13,9,34,92])]
#guard patchTest (utf8 r#"{"\uD83C\uDF31":null,"🌱""# ++ [255]) == .inl "duplicate patch key"
#guard patchTest (utf8 r#"{"x":null,"\u0078":null}"#) == .inl "duplicate patch key"
#guard patchTest (utf8 r#"{"x":""# ++ [192,175,34,125]) == .inl "invalid JSON patch"
#guard [r#"{"x":"\udfff"}"#, r#"{"k":"\ud800\u0041"}"#, r#"{"k":true}"#,
  r#"{"x":null,}"#, r#"{"x":null "x":null}"#, "{}!"].all
  (fun s => patchTest (utf8 s) == .inl "invalid JSON patch")

-- Proof-only names for the private parser loop. Keep case analysis and
-- any generated match helpers in PatchErrors, outside the CLI.
namespace Patch.Spec
noncomputable abbrev loop := members
noncomputable abbrev finish := finishObject
noncomputable abbrev skip := spaces
end Patch.Spec

end Tig
