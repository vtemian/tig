import TwoPass
import Probed

namespace Tig.Revision
open PathEffects

theorem address_size (raw : Bytes) : (utf8 (address raw)).length = 64 := by
  have n := (Probe.leaf (address_valid raw)).1
  simp at n
  omega

-- Project the reference nested map to an arbitrary slot and an arbitrary
-- query. The two need not match. The outer option records membership,
-- including the case of a pending deletion.
def routed (edits : Changes) (tag q : String) :=
  (edits.filter (fun p => slot p.1 == tag)).reverse.lookup q

theorem route (edits : Changes) (key value tag q) :
    routed (edits ++ [(key,value)]) tag q =
      if tag = slot key ∧ q = key then some value else routed edits tag q := by
  by_cases same : tag = slot key
  · by_cases hit : q = key
    · simp [routed,same,hit]
    · simp [routed,same,List.lookup,beq_eq_false_iff_ne.mpr hit,hit]
  · simp [routed,same,Ne.symm same]

theorem distribute (edits : Changes) (tag q) :
    routed edits tag q = edits.foldl (fun prior p =>
      if tag = slot p.1 ∧ q = p.1 then some p.2 else prior) none := by
  rw [← List.reverse_reverse edits]
  generalize edits.reverse = rev
  induction rev with
  | nil => rfl
  | cons p prior ih =>
    obtain ⟨k,v⟩ := p
    rw [List.reverse_cons,route,List.foldl_append,ih]
    rfl

theorem applied_at (edits : Changes) (q prior) :
    (routed edits (slot q) q).getD prior = PathEffects.effect q prior edits :=
  (routing edits).2 q prior

def editable (items : Entries) (key : String) (value : Option String) :=
  !(value.isNone && (items.lookup key).isNone)

theorem replace (items : Entries) (key value) :
    applyChanges items [(key,value)] =
      (if editable items key value then .ok (setPath items key value) else .error "unknown key") ∧
    ∀ q, (setPath items key value).lookup q = PathEffects.effect q (items.lookup q) [(key,value)] := by
  constructor
  · simp only [applyChanges,editable]
    split <;> grind
  · intro q
    rw [set_effect]
    by_cases same : q = key
    · simp [same,PathEffects.effect]
    · simp [same,PathEffects.effect,List.lookup,beq_eq_false_iff_ne.mpr same]

theorem absent {items : Entries} {key} (no : items.lookup key = none) :
    editable items key none = false ∧ applyChanges items [(key,none)] = .error "unknown key" ∧
      ∀ q, (setPath items key none).lookup q = items.lookup q := by
  refine ⟨by simp [editable,no],by simp [applyChanges,no],?_⟩
  intro q
  rw [set_effect]
  split
  · next same => rw [same,no]
  · rfl

theorem present {items : Entries} {key id} (hit : items.lookup key = some id) :
    editable items key none = true ∧ applyChanges items [(key,none)] = .ok (setPath items key none) ∧
      (setPath items key none).lookup key = none := by
  simp [editable,applyChanges,hit,set_effect]

theorem replaced {items : Entries} (sorted : Sorted items) (key value) :
    Sorted (alter items key value) ∧
      ∀ q, (alter items key value).lookup q = PathEffects.effect q (items.lookup q) [(key,value)] := by
  refine ⟨sorted_alter sorted _ _,?_⟩
  intro q
  rw [one_edit sorted,← set_effect]
  exact (replace ..).2 q

theorem untouched {edits : Changes} {q : String} (prior)
    (apart : ∀ p ∈ edits, p.1 ≠ q) : PathEffects.effect q prior edits = prior := by
  have no : q ∉ edits.reverse.map Prod.fst := by
    intro hit
    obtain ⟨p,h,eq⟩ := List.mem_map.mp hit
    exact apart p (List.mem_reverse.mp h) eq
  have miss : edits.reverse.lookup q = none := List.lookup_eq_none_iff.mpr fun p h =>
    bne_iff_ne.mpr fun eq => no (List.mem_map.mpr ⟨p,h,eq.symm⟩)
  simp [PathEffects.effect,miss]

theorem retained {edits : Changes} {old next : Entries} {q : String}
    (effects : ∀ k, next.lookup k = PathEffects.effect k (old.lookup k) edits)
    (apart : ∀ p ∈ edits, p.1 ≠ q) : next.lookup q = old.lookup q :=
  (effects q).trans (untouched _ apart)

def bucketID (items : Entries) : Option String :=
  if items.isEmpty then none else some (address (bucket items))

theorem root_lookup (root : Entries) (key items q) :
    (setPath root key (bucketID items)).lookup q =
      if q = key then (if items = [] then none else some (address (bucket items)))
      else root.lookup q := by
  simp [set_effect,bucketID]

theorem revised {dir root batch key items t next pending}
    (run : Script.Runs ((saveBucket (root,batch) (key,items)).run dir) t (.ok (next,pending))) :
    next = setPath root key (bucketID items) ∧ ∀ q, next.lookup q =
      if q = key then (if items = [] then none else some (address (bucket items)))
      else root.lookup q := by
  have same : next = setPath root key (bucketID items) := by
    simp only [saveBucket] at run
    split at run
    · next empty =>
      cases run
      simp at empty
      simp [bucketID,empty]
    · next nonempty =>
      obtain ⟨_,_,_,_,_,after⟩ := Probe.split_run run
      obtain ⟨_,_,_,_,_,tail⟩ := Probe.split_run after
      obtain ⟨⟨id,more⟩,body,_,_,ran,last⟩ := Probe.split_run tail
      cases last
      have hash : id = address (bucket items) := (Numbered.Trial.proposed
        (x := ⟨batch,bucket items,id,body,more⟩) ran).1
      simp at nonempty
      simp [bucketID,nonempty,hash]
  exact ⟨same,fun q => same ▸ root_lookup root key items q⟩

end Tig.Revision
