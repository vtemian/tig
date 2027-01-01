import Available

namespace Tig.Lookup
open Probe

-- Record exactly which subtree was requested, including the case where
-- a lookup returns without issuing a single I/O request.
inductive Root (dir : UInt32) (b : Batch) (j : Journal) (id : String) :
    Trace → Result Snapshot → Prop where
  | absent : seen j id = false → Root dir b j id [] (.error "unpublished snapshot")
  | read {t out} : seen j id = true → Decoded dir b id readSnapshot t out →
      Root dir b j id t out

inductive Child (dir : UInt32) (b : Batch) (items : Entries) (q : String) :
    Trace → Result Bytes → Prop where
  | absent : items.lookup q = none → Child dir b items q [] (.error "unknown key")
  | read {id t out} : items.lookup q = some id → Decoded dir b id (strip "blob") t out →
      Child dir b items q t out

inductive Searched (dir : UInt32) (b : Batch) (tree : Entries) (q : String) :
    Trace → Result Bytes → Prop where
  | absent : tree.lookup (slot q) = none → Searched dir b tree q [] (.error "unknown key")
  | failed {id t e} : tree.lookup (slot q) = some id →
      Decoded dir b id (fun raw => readBucket raw (slot q)) t (.error e) →
      Searched dir b tree q t (.error e)
  | read {id a items c out} : tree.lookup (slot q) = some id →
      Decoded dir b id (fun raw => readBucket raw (slot q)) a (.ok items) →
      Child dir b items q c out → Searched dir b tree q (a ++ c) out

inductive Looked (dir : UInt32) (b : Batch) (j : Journal) (id q : String) :
    Trace → Result Bytes → Prop where
  | failed {t e} : Root dir b j id t (.error e) → Looked dir b j id q t (.error e)
  | read {a s c out} : Root dir b j id a (.ok s) → Searched dir b s.tree q c out →
      Looked dir b j id q (a ++ c) out

theorem Root.walk {d b j id t out} (h : Root d b j id t out) : Walk d t := by
  cases h with
  | absent => exact .still
  | read _ r => exact r.walk

theorem Child.walk {d b items q t out} (h : Child d b items q t out) : Walk d t := by
  cases h with
  | absent => exact .still
  | read _ r => exact r.walk

theorem Searched.walk {d b tree q t out} (h : Searched d b tree q t out) : Walk d t := by
  cases h with
  | absent => exact .still
  | failed _ r => exact r.walk
  | read _ r c => exact r.walk.join c.walk

theorem Looked.walk {d b j id q t out} (h : Looked d b j id q t out) : Walk d t := by
  cases h with
  | failed r => exact r.walk
  | read r s => exact r.walk.join s.walk

theorem root {d id t out} {v : View} (h : Script.Runs ((v.root id).run d) t out) :
    Root d [] v.log id t out := by
  unfold View.root at h
  split at h
  · next yes => exact .read yes (decoded h)
  · next no =>
    cases h
    exact .absent (Bool.eq_false_iff.mpr no)

def search (tree : Entries) (q : String) : Probe Bytes := do
  let some key := tree.lookup (slot q) | .fail "unknown key"
  let items ← child [] (slot q) key
  let some id := items.lookup q | .fail "unknown key"
  payload [] id

private theorem miss {v : Option String} (h : ∀ id, v = some id → False) : v = none := by
  cases v with
  | none => rfl
  | some id => exact False.elim (h id rfl)

theorem searched {d tree q t out} (h : Script.Runs ((search tree q).run d) t out) :
    Searched d [] tree q t out := by
  unfold search at h
  split at h
  · next key hit =>
    rcases split_any h with ⟨e,rfl,r⟩ | ⟨items,a,c,rfl,r,last⟩
    · exact .failed hit (decoded r)
    · refine .read hit (decoded r) ?_
      split at last
      · next id found => exact .read found (decoded last)
      · next missing => cases last; exact .absent (miss missing)
  · next missing => cases h; exact .absent (miss missing)

theorem cat {d id q t out} {v : View} (h : Script.Runs ((v.cat id q).run d) t out) :
    Looked d [] v.log id q t out := by
  change Script.Runs ((v.root id >>= fun s => search s.tree q).run d) t out at h
  rcases split_any h with ⟨e,rfl,r⟩ | ⟨s,a,c,rfl,r,last⟩
  · exact .failed (root r)
  · exact .read (root r) (searched last)

-- No file-map, collision resistance or successful repository audit assumed.
theorem Looked.success {d b j id q t data} (h : Looked d b j id q t (.ok data)) :
    ∃ raw s node items leaf,
      address raw = id ∧ readSnapshot raw = .ok s ∧
      s.tree.lookup (slot q) = some (address node) ∧ readBucket node (slot q) = .ok items ∧
      items.lookup q = some (address leaf) ∧ strip "blob" leaf = .ok data := by
  cases h with
  | read r s =>
    cases r with
    | read _ x =>
      cases s with
      | read slotHit y c =>
        cases c with
        | read pathHit z =>
          obtain ⟨raw,_,a,p⟩ := x.success
          obtain ⟨node,_,u,v⟩ := y.success
          obtain ⟨leaf,_,k,w⟩ := z.success
          exact ⟨raw,_,node,_,leaf,a,p,u ▸ slotHit,v,k ▸ pathHit,w⟩

end Tig.Lookup
