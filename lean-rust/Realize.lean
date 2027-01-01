import Reconstructed
import Slots
import Flatten

namespace Tig.Numbered.Realize
open Dictionary
attribute [local instance] probeLaws

-- Decode independently of any incoming edge. Numeric validation also
-- accepts mixed-case hexadecimal bytes, even though CLI slot names
-- are always generated in the lowercase spelling.
def rawBucket (raw : Bytes) : Result Entries := do
  let body ← strip "bucket" raw
  let entries ← readPairs false "" body (body.length+1)
  if entries.isEmpty then throw "empty bucket"
  return entries

def validate (raw key : Bytes) : Option Entries :=
  match rawBucket raw, Slots.parse key with
  | .ok entries, some n => if Slots.fits n (Slots.items entries) then some entries else none
  | _, _ => none

theorem decoded {raw entries} (ok : rawBucket raw = .ok entries) :
    raw = bucket entries ∧ Ordered false "" entries ∧ entries ≠ [] ∧
    ∃ body, strip "bucket" raw = .ok body ∧
      readPairs false "" body (body.length+1) = .ok entries := by
  obtain ⟨body,tag,h⟩ := result_step ok
  obtain ⟨items,read,h⟩ := result_step h
  simp only [pure_bind,Ordinary.thrown] at h
  split at h
  · contradiction
  · next ne =>
    cases h
    exact ⟨by rw [tag_sound tag,(pairs_inverse read).1]; rfl,ordered_pairs read,
      by simpa using ne,body,tag,read⟩

theorem validated {raw key entries} (ok : validate raw key = some entries) :
    rawBucket raw = .ok entries ∧ ∃ n, Slots.parse key = some n ∧
      ∀ p ∈ entries, pathSlot p.1 = n := by
  unfold validate at ok
  split at ok
  · next items n read parsed =>
    split at ok
    · next fits =>
      cases ok
      refine ⟨read,n,parsed,fun p mem => ?_⟩
      rw [Slots.fits,Bool.and_eq_true] at fits
      have all := fits.2
      exact eq_of_beq (List.all_eq_true.mp all (utf8 p.1,utf8 p.2)
        (List.mem_map.mpr ⟨p,mem,rfl⟩))
    · contradiction
  · contradiction

-- Exact agreement on the tag produced for any path, for arbitrary
-- input bytes, including malformed objects.
theorem canonical (raw : Bytes) (path : String) (entries : Entries) :
    validate raw (utf8 (slot path)) = some entries ↔ readBucket raw (slot path) = .ok entries := by
  constructor
  · intro valid
    obtain ⟨read,n,parsed,all⟩ := validated valid
    obtain ⟨rfl,order,ne,_⟩ := decoded read
    have same : pathSlot path = n := by
      rw [← (Slots.compiled path).1] at parsed
      exact Option.some.inj ((Slots.slot_index_agrees _).symm.trans parsed)
    apply bucket_exact order (by simp [ne])
    apply List.all_eq_true.mpr
    intro p mem
    have eq := UInt8.toNat_inj.mp ((all p mem).trans same.symm)
    exact beq_iff_eq.mpr (congrArg (fun b => String.mk (byteHex b)) eq)
  · intro ok
    obtain ⟨parsed,check⟩ := Slots.validated ok
    have fits := (Slots.rescan _ _).symm.trans (beq_iff_eq.mpr check)
    obtain ⟨body,tag,h⟩ := result_step ok
    obtain ⟨items,read,h⟩ := result_step h
    simp only [pure_bind,Ordinary.thrown] at h
    split at h
    · contradiction
    · next ne =>
      split at h
      · contradiction
      cases h
      have good : rawBucket raw = .ok entries := by
        simp [rawBucket,tag,read,ne,Bind.bind,Except.bind,pure,Except.pure]
      simp [validate,good,parsed,fits]

theorem blob_info (a : Dictionary) {raw payload} (ok : strip "blob" raw = .ok payload) :
    a.decode raw = {kind := 1} := by
  rw [tag_sound ok,decode]
  cases snap : readSnapshot (tagged "blob" payload) with
  | ok s =>
    have impossible := congrArg (List.take 1) (snapshot_inverse snap).1
    exact False.elim ((by decide : ([98] : Bytes) ≠ [115]) impossible)
  | error =>
    cases tag : strip "bucket" (tagged "blob" payload) with
    | ok body =>
      have impossible := congrArg (List.take 2) (tag_sound tag)
      exact False.elim ((by decide : ([98,108] : Bytes) ≠ [98,117]) impossible)
    | error => simp [tag_exact]; rfl

theorem checked_bucket (a : Dictionary) {raw key entries}
    (ok : validate raw key = some entries) :
    let n := (Slots.parse key).getD 0
    a.decode raw = ⟨2,n,(0,0),a.children pathSlot entries⟩ ∧
    (∀ p ∈ entries, pathSlot p.1 = n) ∧ (a.children pathSlot entries).length ≠ 0 := by
  obtain ⟨read,n,parsed,all⟩ := validated ok
  obtain ⟨_,_,ne,body,tag,pairs⟩ := decoded read
  simp only [parsed,Option.getD_some]
  refine ⟨?_,all,by simp [children,ne]⟩
  rw [decode]
  cases snap : readSnapshot raw with
  | ok s =>
    have impossible := congrArg (List.take 1) ((tag_sound tag).symm.trans (snapshot_inverse snap).1)
    exact False.elim ((by decide : ([98] : Bytes) ≠ [115]) impossible)
  | error =>
    simp only [tag,pairs]
    cases entries with
    | nil => contradiction
    | cons p ps => rw [bucketInfo,all p (by simp)]

theorem source {a : Dictionary} {f g id raw} (src : a.Source f id raw) (grow : Extends f g) :
    a.available f (a.code id) = true ∧ a.code id ≠ 0 ∧
    a.code id = (a.codec g).digest (a.code id) ∧ a.info g (a.code id) = a.decode raw := by
  obtain ⟨nz,has,digest⟩ := src.realize grow
  exact ⟨has,nz,digest.symm,src.info grow⟩

theorem leaf {a : Dictionary} {f g id} (ok : a.Leaf f id) (grow : Extends f g) :
    Layers.blobs (a.available f) (a.codec g) (a.code id) = a.code id ∧ a.code id ≠ 0 ∧
    Graph.kind (a.codec g) (a.code id) = 1 ∧ ((a.codec g).info (a.code id)).tag = 0 := by
  obtain ⟨hit,nz⟩ := ok.indexed grow
  exact ⟨hit,nz,by simp [Graph.kind,nz,codec,ok.info grow]⟩

theorem branch {a : Dictionary} {f g e} (ok : a.Branch f e) (grow : Extends f g) :
    Layers.parts (a.available f) (a.codec g) (a.code e.2) = a.code e.2 ∧ a.code e.2 ≠ 0 ∧
    Graph.kind (a.codec g) (a.code e.2) = 2 ∧ ((a.codec g).info (a.code e.2)).tag = slotNumber e.1 := by
  obtain ⟨hit,nz⟩ := ok.indexed grow
  obtain ⟨_,_,info,_⟩ := ok.info grow
  exact ⟨hit,nz,by simp [Graph.kind,nz,codec,info]⟩

theorem root {a : Dictionary} {f g id} (ok : a.Root f id) (grow : Extends f g) :
    a.available f (a.code id) = true ∧
    Graph.Object (a.codec g) (Layers.parts (a.available f) (a.codec g)) (a.code id) (a.code id) :=
  (ok.indexed grow).2

end Tig.Numbered.Realize
