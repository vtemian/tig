import Materialize

namespace Tig

-- During the fold the program has checked the blobs, but may not yet
-- have checked the encoded bucket's ordering and slot. Track both phases.
def StoredBucket (f : Probe.Files) (id : String) : Prop :=
  ∃ items, Backed f [] id (bucket items) ∧ ∀ p ∈ items, BlobBacked f p.2

theorem StoredBucket.grow {f g id} (stored : StoredBucket f id) (keep : Extends f g) :
    StoredBucket g id := by
  obtain ⟨items,raw,all⟩ := stored
  refine ⟨items,keep.backed raw,?_⟩
  intro p mem
  obtain ⟨bytes,obj⟩ := all p mem
  exact ⟨bytes,keep.backed obj⟩

def Staged (f : Probe.Files) (state : Entries × Batch) :=
  Fresh f state.2 ∧ ∀ edge ∈ state.1, StoredBucket (overlay f state.2) edge.2

theorem save_closed {f state final part} (good : Staged f state)
    (ok : Probe.inspect f (saveBucket state part) = .ok final) :
    Staged f final ∧ state.2 ⊆ final.2 := by
  obtain ⟨tree,batch⟩ := state
  obtain ⟨tag,items⟩ := part
  obtain ⟨fresh,edges⟩ := good
  simp only [saveBucket] at ok
  split at ok
  · cases ok
    refine ⟨⟨fresh,?_⟩,.refl _⟩
    exact fun e mem => edges e (List.mem_filter.mp mem).1
  · obtain ⟨_,_,tail⟩ := Probe.sequence ok
    obtain ⟨⟨⟩,checks,tail⟩ := Probe.sequence tail
    obtain ⟨⟨id,b⟩,stored,done⟩ := Probe.sequence tail
    cases done
    obtain ⟨_,new,sub,obj⟩ := reserved fresh stored
    have grow := new.grows sub
    refine ⟨⟨new,?_⟩,sub⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | old
    · refine ⟨items,obj.flush,?_⟩
      intro p inside
      obtain ⟨bytes,raw⟩ := checked_blobs checks p inside
      exact ⟨bytes,grow.backed raw.flush⟩
    · exact (edges e (List.mem_filter.mp old).1).grow grow

theorem fold_closed {f state final parts} (good : Staged f state)
    (ok : Probe.inspect f (List.foldlM saveBucket state parts) = .ok final) :
    Staged f final ∧ state.2 ⊆ final.2 := by
  induction parts generalizing state with
  | nil => cases ok; exact ⟨good,.refl _⟩
  | cons p tail ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,h,rest⟩ := Probe.sequence ok
    obtain ⟨nextGood,sub⟩ := save_closed good h
    obtain ⟨finalGood,more⟩ := ih nextGood rest
    exact ⟨finalGood,sub.trans more⟩

private def verifyBuckets (tree : Entries) (b : Batch) : Probe PUnit :=
  forIn tree PUnit.unit fun (tag,id) _ => do
    let _ ← child b tag id
    pure PUnit.unit
    pure (.yield PUnit.unit)

private theorem each_bucket {tree b f u} (ok : Probe.inspect f (verifyBuckets tree b) = .ok u) :
    ∀ e ∈ tree, ∃ items, Probe.inspect f (child b e.1 e.2) = .ok items := by
  induction tree with
  | nil => simp
  | cons e tail ih =>
    obtain ⟨tag,id⟩ := e
    unfold verifyBuckets at ok
    rw [List.forIn_cons] at ok
    obtain ⟨step,one,rest⟩ := Probe.sequence ok
    obtain ⟨items,read,done⟩ := Probe.sequence one
    cases done
    intro edge mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨items,read⟩
    · exact ih rest edge old

theorem StoredBucket.closed {f b id tag items}
    (stored : StoredBucket (overlay f b) id)
    (read : Probe.inspect f (child b tag id) = .ok items)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f b)) :
    BucketBacked (overlay f b) (tag,id) := by
  obtain ⟨old,raw,all⟩ := stored
  obtain ⟨obj,_,ne,slots⟩ := bucket_link read
  have eq := bucket_equal inj (raw.unique obj.flush) (raw.size limit)
  subst old
  obtain ⟨bytes,loaded,decode⟩ := Probe.sequence read
  rw [Probe.inspect_lift] at decode
  rw [(bucket_inverse decode).1] at decode
  exact ⟨items,raw,decode,ne,fun p mem => ⟨slots p mem,all p mem⟩⟩

theorem prepare_name {f v b r g p} (ok : Probe.inspect f (prepare v b r g) = .ok p) :
    validRef p.row.name = true := by
  rw [(prepare_link ok).2.1]
  unfold prepare at ok
  split at ok
  · contradiction
  · next valid => simpa using valid

theorem staged_parent {f v expected batch s} (fresh : Fresh f batch) (parent : TreeBacked f expected)
    (root : Probe.inspect f (View.root v expected) = .ok s) : Staged f (s.tree,batch) := by
  unfold View.root at root
  split at root <;> try contradiction
  obtain ⟨old,auth,edges⟩ := parent
  have eq := auth.same (snapshot_auth root)
  subst old
  refine ⟨fresh,?_⟩
  intro e mem
  obtain ⟨items,obj,_,_,all⟩ := edges e mem
  exact StoredBucket.grow ⟨items,obj,fun p h => (all p h).2⟩ (fresh.preserves (.refl _))

-- The certificate refers to the new encoded root, not just the input
-- manifests. Its prior root may have been published on any branch.
theorem edit_closed {f v name expected incoming g batch changes p}
    (fresh : Fresh f batch) (parent : TreeBacked f expected)
    (ok : Probe.inspect f (View.edit v name expected incoming g batch changes) = .ok p)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch)) :
    TreeBacked (overlay f p.batch) p.row.next ∧ batch ⊆ p.batch ∧
      Authenticated (overlay f p.batch) p.row.next p.target ∧ validRef p.row.name = true := by
  unfold View.edit at ok
  obtain ⟨s,root,h⟩ := Probe.sequence ok
  have start := staged_parent fresh parent root
  obtain ⟨_,_,h⟩ := Probe.sequence h
  obtain ⟨_,_,h⟩ := Probe.sequence h
  obtain ⟨⟨tree,b⟩,fold,h⟩ := Probe.sequence h
  obtain ⟨⟨good,stored⟩,sub⟩ := fold_closed start fold
  obtain ⟨_,checked,h⟩ := Probe.sequence h
  obtain ⟨⟨key,result⟩,put,h⟩ := Probe.sequence h
  dsimp only at h
  split at h
  · contradiction
  · obtain ⟨_,row,batchEq,_,read⟩ := prepare_link h
    rw [batchEq] at limit ⊢
    rw [row]
    obtain ⟨_,final,more,disk⟩ := reserved good put
    have keep := final.grows more
    have same := snapshot_equal inj ((snapshot_link read).1.unique disk)
      ((snapshot_link read).1.flush.size limit)
    refine ⟨⟨p.target,flush_snapshot read,?_⟩,sub.trans more,flush_snapshot read,by rw [← row]; exact prepare_name h⟩
    rw [same]
    intro edge mem
    obtain ⟨items,childRead⟩ := each_bucket (tree := sortedByKey tree) (b := b) checked edge mem
    have bounded : BoundedObjects (overlay f b) :=
      fun k bs valid obj => limit k bs valid (keep k bs valid obj)
    have earlier := stored edge (List.mem_mergeSort.mp mem)
    exact keep.bucket (earlier.closed childRead inj bounded)

end Tig
