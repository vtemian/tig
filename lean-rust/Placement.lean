import Payload

namespace Tig

private theorem larger {root prev items} (valid : Checked root prev items) :
    ∀ p ∈ items, prev < p.1 := by
  induction items generalizing prev with
  | nil => simp
  | cons pair tail ih =>
    obtain ⟨k,v⟩ := pair
    obtain ⟨one,rest⟩ := valid
    unfold entryCheck at one
    have lt : prev < k := by
      split at one
      · contradiction
      · next good => simp at good; exact good.1
    intro p mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact lt
    · exact String.lt_trans lt (ih rest p old)

theorem Checked.keys {root prev items} (valid : Checked root prev items) :
    (items.map Prod.fst).Nodup := by
  induction items generalizing prev with
  | nil => simp
  | cons pair tail ih =>
    obtain ⟨k,v⟩ := pair
    obtain ⟨_,rest⟩ := valid
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih rest⟩
    intro mem
    obtain ⟨p,h,eq⟩ := List.mem_map.mp mem
    have lt := larger rest p h
    rw [eq] at lt
    exact String.lt_irrefl k lt

-- Removing the last path in a bucket removes the bucket itself.
def Located (f : Probe.Files) (tree : Entries) (path : String) (value : Option String) : Prop :=
  (tree.lookup (slot path) = none ∧ value = none) ∨
    ∃ b items, tree.lookup (slot path) = some b ∧
      Backed f [] b (bucket items) ∧ Effect items path value

theorem Located.move {f g tree tree' path value} (old : Located f tree path value)
    (keep : Extends f g) (eq : List.lookup (slot path) tree' = tree.lookup (slot path)) :
    Located g tree' path value := by
  unfold Located
  rw [eq]
  rcases old with empty | ⟨b,items,edge,obj,hit⟩
  · exact .inl empty
  · exact .inr ⟨b,items,edge,keep.backed obj,hit⟩

private theorem save_effect {f state final part path value}
    (good : Staged f state) (ok : Probe.inspect f (saveBucket state part) = .ok final)
    (change : slot path = part.1 → Effect part.2 path value)
    (other : slot path ≠ part.1 → Located (overlay f state.2) state.1 path value) :
    Located (overlay f final.2) final.1 path value := by
  obtain ⟨tree,batch⟩ := state
  obtain ⟨tag,items⟩ := part
  simp only [saveBucket] at ok
  split at ok
  · next blank =>
    cases ok
    by_cases same : slot path = tag
    · have effect := change same
      refine .inl ⟨by simp [set_effect,same],?_⟩
      cases value with
      | none => rfl
      | some id =>
        have mem : (path,id) ∈ items := effect
        rw [List.isEmpty_iff.mp blank] at mem
        contradiction
    · exact (other same).move (.refl _) (by simp [set_effect,same])
  · obtain ⟨_,_,tail⟩ := Probe.sequence ok
    obtain ⟨_,_,tail⟩ := Probe.sequence tail
    obtain ⟨⟨id,b⟩,stored,done⟩ := Probe.sequence tail
    cases done
    obtain ⟨_,new,sub,obj⟩ := reserved good.1 stored
    by_cases same : slot path = tag
    · exact .inr ⟨id,items,by simp [set_effect,same],obj.flush,change same⟩
    · exact (other same).move (new.grows sub) (by simp [set_effect,same])

theorem fold_effect {f state final parts path value} (good : Staged f state)
    (ok : Probe.inspect f (List.foldlM saveBucket state parts) = .ok final)
    (change : ∀ part ∈ parts, slot path = part.1 → Effect part.2 path value)
    (prior : slot path ∉ parts.map Prod.fst → Located (overlay f state.2) state.1 path value) :
    Located (overlay f final.2) final.1 path value := by
  induction parts generalizing state with
  | nil => cases ok; exact prior (by simp)
  | cons p tail ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,one,rest⟩ := Probe.sequence ok
    apply ih (save_closed good one).1 rest (fun x mem => change x (List.mem_cons_of_mem _ mem))
    intro absent
    apply save_effect good one (change p (by simp))
    exact fun diff => prior (by simp [diff,absent])

private theorem sorted_lookup {tree : Entries} (valid : Checked true "" (sortedByKey tree))
    (tag : String) : (sortedByKey tree).lookup tag = tree.lookup tag := by
  cases hit : tree.lookup tag with
  | some id => exact member_lookup valid.keys (List.mem_mergeSort.mpr (lookup_member hit))
  | none =>
    exact List.lookup_eq_none_iff.mpr fun p mem =>
      List.lookup_eq_none_iff.mp hit p (List.mem_mergeSort.mp mem)

theorem edit_from_slots {f v name expected incoming g batch changes p path value}
    (fresh : Fresh f batch) (parent : TreeBacked f expected)
    (ok : Probe.inspect f (View.edit v name expected incoming g batch changes) = .ok p)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch))
    (slots : ∀ s inputs dirty, Probe.inspect f (v.root expected) = .ok s →
      Probe.inspect f (changes.foldlM (prefetch s.tree batch) []) = .ok inputs →
      rebuild s.tree inputs changes = .ok dirty →
      (∀ part ∈ dirty, slot path = part.1 → Effect part.2 path value) ∧
        (slot path ∉ dirty.map Prod.fst → Located (overlay f batch) s.tree path value)) :
    Located (overlay f p.batch) p.target.tree path value := by
  unfold View.edit at ok
  obtain ⟨s,root,h⟩ := Probe.sequence ok
  have start := staged_parent fresh parent root
  obtain ⟨inputs,pre,h⟩ := Probe.sequence h
  obtain ⟨dirty,rebuilt,h⟩ := Probe.sequence h
  rw [Probe.inspect_lift] at rebuilt
  obtain ⟨all,prior⟩ := slots s inputs dirty root pre rebuilt
  obtain ⟨⟨tree,b⟩,fold,h⟩ := Probe.sequence h
  have placed := fold_effect start fold all prior
  obtain ⟨_,_,h⟩ := Probe.sequence h
  obtain ⟨⟨key,result⟩,put,h⟩ := Probe.sequence h
  dsimp only at h
  split at h
  · contradiction
  · obtain ⟨_,_,batchEq,_,read⟩ := prepare_link h
    rw [batchEq] at limit ⊢
    obtain ⟨_,final,more,disk⟩ := reserved (batch_fresh fresh fold) put
    obtain ⟨obj,_,checked⟩ := snapshot_link read
    have same := snapshot_equal inj (obj.unique disk) (obj.flush.size limit)
    rw [same] at checked ⊢
    exact placed.move (final.grows more) (sorted_lookup checked _)

theorem edit_effect {f v name expected incoming g batch changes p path value}
    (fresh : Fresh f batch) (parent : TreeBacked f expected)
    (ok : Probe.inspect f (View.edit v name expected incoming g batch changes) = .ok p)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch))
    (uniqueKeys : (changes.map Prod.fst).Nodup) (mem : (path,value) ∈ changes) :
    Located (overlay f p.batch) p.target.tree path value := by
  apply edit_from_slots fresh parent ok inj limit
  intro s inputs dirty _ _ rebuilt
  obtain ⟨touched,all⟩ := rebuilt_values uniqueKeys mem rebuilt
  exact ⟨all,fun no => False.elim (no touched)⟩

end Tig
