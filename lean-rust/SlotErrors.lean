import FlattenStep
import Segments

namespace Tig.Numbered.Slots
open Realize

-- Reconstruct the reference call with its numeric edge check and
-- precedence of decoder, tag and alignment failures.
def run (raw key : Bytes) : Result Entries :=
  match rawBucket raw with
  | .error e => .error e
  | .ok m => match parse key with
    | none => .error "invalid slot"
    | some n => if check n (items m) == 1 then .ok m else .error "wrong bucket slot"

def problem (raw key : Bytes) : String :=
  match rawBucket raw with
  | .error e => e
  | .ok _ => if (parse key).isSome then "wrong bucket slot" else "invalid slot"

theorem returns (raw key) :
    run raw key = match validate raw key with
      | none => .error (problem raw key)
      | some m => .ok m := by
  unfold run validate problem
  cases rawBucket raw with
  | error => rfl
  | ok m =>
    cases parse key with
    | none => rfl
    | some n =>
      simp only [rescan]
      cases fits n (items m) <;> rfl

theorem rejected {raw key m n} (read : rawBucket raw = .ok m)
    (tag : parse key = some n) (bad : check n (items m) ≠ 1) :
    validate raw key = none ∧ run raw key = .error "wrong bucket slot" := by
  have fail := (rescan n (items m)).symm.trans (beq_eq_false_iff_ne.mpr bad)
  simp [validate,run,read,tag,rescan,fail]

private def charOK (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f')

set_option maxRecDepth 4096 in
private theorem numeral {c} (h : charOK c = true) :
    ∃ i : Fin 16, c = hexDigit i.val.toUInt8 := by
  have digits : (48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57) ∨
      (97 ≤ c.val.toNat ∧ c.val.toNat ≤ 102) := by
    change ((c.val ≥ 48 && c.val ≤ 57) || ((97 : UInt32) ≤ c.val && c.val ≤ 102)) = true at h
    simpa [UInt32.le_iff_toNat_le,ge_iff_le] using h
  have encode : ∀ i : Fin 16, (hexDigit i.val.toUInt8).val.toNat =
      if i.val < 10 then 48 + i.val else 87 + i.val := by decide
  let i : Fin 16 := ⟨if c.val.toNat ≤ 57 then c.val.toNat - 48 else c.val.toNat - 87,by split <;> omega⟩
  refine ⟨i,Char.ext (UInt32.toNat_inj.mp ?_)⟩
  rw [encode]
  simp only [i]
  split <;> split <;> omega

set_option maxRecDepth 4096 in
theorem canonical_tag {k} (valid : hexWord 2 k = true) :
    (parse (utf8 k)).isSome = true ∧ (utf8 k).all (LogCodec.allowed false) = true := by
  have spell : ∀ i j : Fin 16,
      let key := utf8 (String.mk [hexDigit i.val.toUInt8,hexDigit j.val.toUInt8])
      (parse key).isSome = true ∧ key.all (LogCodec.allowed false) = true := by decide
  obtain ⟨cs⟩ := k
  change (cs.length == 2 && cs.all charOK) = true at valid
  match cs with
  | [] | [_] | _::_::_::_ => simp at valid
  | [a,b] =>
    simp only [Bool.and_eq_true,List.all_cons] at valid
    obtain ⟨i,rfl⟩ := numeral valid.2.1
    obtain ⟨j,rfl⟩ := numeral valid.2.2.1
    exact spell i j

private theorem factor (raw k) :
    readBucket raw k = match rawBucket raw with
      | .error e => .error e
      | .ok m => if m.all (fun kv => slot kv.1 == k) then .ok m else .error "wrong bucket slot" := by
  unfold readBucket rawBucket
  cases strip "bucket" raw with
  | error => rfl
  | ok bytes =>
    simp only [Bind.bind,Except.bind]
    cases readPairs false "" bytes (bytes.length+1) with
    | error => rfl
    | ok m =>
      cases empty : m.isEmpty <;> cases aligned : m.all (fun kv => slot kv.1 == k) <;>
        simp [pure,Except.pure,empty,aligned]

theorem executable {k} (valid : hexWord 2 k = true) (raw) :
    readBucket raw k = run raw (utf8 k) := by
  obtain ⟨tag,lower⟩ := canonical_tag valid
  cases stored : rawBucket raw with
  | error => rw [factor,run,stored]
  | ok m =>
    have same : ∀ xs, readBucket raw k = .ok xs ↔ validate raw (utf8 k) = some xs := by
      intro xs
      constructor
      · intro read
        obtain ⟨_,_,ne,aligned⟩ := bucket_inverse read
        obtain ⟨p,h⟩ := List.exists_mem_of_ne_nil _ ne
        rw [← aligned p h] at read ⊢
        exact (Realize.canonical _ _ _).mpr read
      · intro good
        obtain ⟨_,_,ne,_⟩ := Realize.decoded (Realize.validated good).1
        obtain ⟨p,h⟩ := List.exists_mem_of_ne_nil _ ne
        have keys := (Query.numeric_shape good).1
        have eq := utf8_injective (Listing.placement lower good (member_lookup (PathEffects.keys keys) h))
        rw [← eq] at good ⊢
        exact (Realize.canonical _ _ _).mp good
    rw [returns]
    cases parsed : validate raw (utf8 k) with
    | some xs => exact (same xs).mpr parsed
    | none =>
      rw [factor,stored,problem,stored,tag]
      simp only [if_true]
      split
      · next all =>
        have ok : readBucket raw k = .ok m := by rw [factor,stored]; simp [all]
        rw [(same m).mp ok] at parsed
        contradiction
      · rfl

theorem packed {k} (valid : hexWord 2 k = true) (a : ByteArray) :
    Packed.bucketAt a k = run (unpack a) (utf8 k) :=
  (Packed.bucketAt_exact a k).trans (executable valid _)

end Tig.Numbered.Slots
