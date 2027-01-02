import GenesisDecision

namespace Tig.Preflight
open Numbered Ancestry MergeSource MergeDecision

variable {dir : UInt32} {v : View} {x y baseID name e : String} {replay t u w : Trace}
  {a : Dictionary} {seed : a.Seeded} {b l r : Entries}

def Apart {α : Type} (old left right : α) := left ≠ old ∧ right ≠ old ∧ left ≠ right

def FileConflict (dir : UInt32) (baseID x y : String) (t : Trace) (b l r : Entries) :=
  ∃ q, Apart (b.lookup q) (l.lookup q) (r.lookup q) ∧
    ∀ f, Probe.Stable dir f t → ∃ old left right,
      Tx.Readback f baseID q old ∧ Tx.Readback f x q left ∧ Tx.Readback f y q right ∧
      Apart old left right

private theorem identified {id f m} (h : Listing.Exact f id m) (q : String) :
    ∃ value, Tx.Readback f id q value ∧ m.lookup q = value.map blobKey := by
  obtain ⟨value,read,_⟩ := Contents.retained h.1 q
  refine ⟨value,Tx.readback h.1 read,?_⟩
  rw [Contents.readFile,h.2.2 q] at read
  exact Contents.identified read

-- Fix the conflicting path before interpreting any image. Equality of
-- payloads would force equality of their IDs by determinism alone.
theorem stored_conflict (old : Listing.Manifest dir v baseID t b)
    (ours : Listing.Manifest dir v x u l) (theirs : Listing.Manifest dir v y w r)
    (conflict : Choices.ConflictAt b l r) :
    FileConflict dir baseID x y (t ++ (u ++ w)) b l r := by
  obtain ⟨q,left,right,diff⟩ := Choices.conflicting_files conflict
  refine ⟨q,⟨left,right,diff⟩,?_⟩
  intro f stable
  obtain ⟨first,after⟩ := stable.split old.walk (ours.walk.join theirs.walk)
  obtain ⟨second,third⟩ := after.split ours.walk theirs.walk
  obtain ⟨p,hp,bp⟩ := identified (old.exact first) q
  obtain ⟨s,hs,ls⟩ := identified (ours.exact second) q
  obtain ⟨z,hz,rz⟩ := identified (theirs.exact third) q
  rw [bp,ls] at left
  rw [bp,rz] at right
  rw [ls,rz] at diff
  exact ⟨p,s,z,hp,hs,hz,fun eq => left (by rw [eq]),fun eq => right (by rw [eq]),
    fun eq => diff (by rw [eq])⟩

private theorem current_seen {j : Journal} (ok : head name j = some x) : seen j x = true := by
  induction j with
  | nil => contradiction
  | cons row rest ih =>
    rw [head] at ok
    split at ok
    · cases ok; simp [seen]
    · exact Bool.or_eq_true_iff.mpr (.inr (ih ok))

theorem current (passed : PatchDecision.Passed v name x) : head name v.log = some x := by
  have good := passed.1
  simp [Probe.Precheck,passed.2.1] at good
  exact good

def Unselectable (a : Dictionary) (seed : a.Seeded) (v : View) (x y : String) :=
  let rs := numbered (a.index seed) v
  (¬ WireIndex.Listed (utf8 y) (MergeDecision.events v)) ∨
    ∃ i j db, PublishedAs a (MergeDecision.events v) rs x i ∧ PublishedAs a (MergeDecision.events v) rs y j ∧
      Log.Bound db rs ∧ ∀ q, ¬ Unique db i j q

theorem unselectable {i j later} (old : Source dir replay v a seed)
    (passed : PatchDecision.Passed v name x)
    (grow : a.Keeps later) (left : later.lookup (utf8 x) = some i)
    (right : later.lookup (utf8 y) = some j)
    (bad : Ancestry.base i j (numbered (a.index seed) v) = 0) : Unselectable a seed v x y := by
  obtain ⟨cover,_,_,table,_,_,cache,loaded⟩ := old
  have fields := Correspondence.complete loaded.fields
  rw [List.reverse_reverse] at fields
  by_cases live : WireIndex.Listed (utf8 y) (MergeDecision.events v)
  · have pub := (visible (a.index seed) v x).mpr (current_seen (current passed))
    have second := (visible (a.index seed) v y).mpr (Power.listed_iff.mp live)
    rw [MergeSource.unchanged seed cover fields grow left right] at bad
    have bound := WireCache.cache_bound cache (fun i => (table i).getD (0,0,0,0))
      (fun _ _ h => by simp [h])
    exact .inr ⟨_,_,_,published_as seed cover fields pub,published_as seed cover fields second,
      bound,fun _ => Ancestry.refused bound (audited _ _) pub second bad⟩
  · exact .inl live

theorem intact_inputs (selected : Selected a (MergeDecision.events v) (numbered (a.index seed) v) x y baseID)
    (bad : Listing.FailedInputs dir v baseID x y t e) (f : Probe.Files)
    (closed : Continuity.Closed f (v.rows.map Prod.fst)) (reads : Probe.Available dir f t) : False := by
  obtain ⟨_,_,_,left,right,root,_⟩ := selected
  have b := Power.listed_iff.mp root.2.2
  have l := Power.listed_iff.mp left.2.2
  have r := Power.listed_iff.mp right.2.2
  have graph := (Continuity.closed_iff _ _).mp closed
  rcases bad with fail | ⟨_,first,_,rfl,old,fail | ⟨_,second,_,rfl,ours,fail⟩⟩
  · exact Listing.broken b (graph.published b) reads fail
  · exact Listing.broken l (graph.published l)
      (reads.within ⟨first,[],by simp,old.walk,.still⟩) fail
  · exact Listing.broken r (graph.published r)
      (reads.within ⟨first ++ second,[],by simp [List.append_assoc],old.walk.join ours.walk,.still⟩) fail

end Tig.Preflight
