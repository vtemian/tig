import References

namespace Tig

attribute [local instance] probeLaws

-- Recover the framing bounds as well as the validity checks from the
-- parser. No assumption about the lengths or encoding of stored fields.
theorem ordered_pairs {root prev data fuel items}
    (ok : readPairs root prev data fuel = .ok items) : Ordered root prev items := by
  induction fuel generalizing prev data items with
  | zero => contradiction
  | succ n ih =>
    rw [readPairs] at ok
    split at ok
    · cases ok; trivial
    · obtain ⟨⟨k,tail⟩,key,h⟩ := result_step ok
      obtain ⟨⟨v,rest⟩,value,h⟩ := result_step h
      obtain ⟨⟨⟩,checked,h⟩ := result_step h
      obtain ⟨xs,read,out⟩ := result_step h
      cases out
      exact ⟨decoded_fits key,decoded_fits value,checked,ih read⟩

private theorem ordered_bucket {data tag items} (ok : readBucket data tag = .ok items) :
    Ordered false "" items := by
  obtain ⟨body,_,h⟩ := result_step ok
  obtain ⟨entries,parsed,h⟩ := result_step h
  simp only [pure_bind,Ordinary.thrown] at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  exact ordered_pairs parsed

def FieldPair (p : String × String) :=
  Fits p.1 ∧ Fits p.2 ∧ validPath p.1 = true ∧ hexWord 64 p.2 = true

private theorem fields {prev items} (ordered : Ordered false prev items) :
    ∀ p ∈ items, FieldPair p := by
  induction items generalizing prev with
  | nil => simp
  | cons pair tail ih =>
    rcases pair with ⟨k,v⟩
    obtain ⟨key,value,check,rest⟩ := ordered
    intro p mem
    rcases List.mem_cons.mp mem with rfl | old
    · refine ⟨key,value,?_⟩
      simp only [entryCheck,Bool.false_and,Bool.not_false,Bool.true_and,Bool.false_eq_true,
        ↓reduceIte] at check
      split at check
      · contradiction
      · next good =>
        split at check
        · contradiction
        · next path => exact ⟨by simpa using path,(by simp at good; exact good.2)⟩
    · exact ih rest p old

private def Group (edge : String × String) (items : Entries) :=
  (items.map Prod.fst).Nodup ∧ (∀ p ∈ items, slot p.1 = edge.1) ∧ ∀ p ∈ items, FieldPair p

-- Distinct root slots separate the key sets of different buckets. A
-- single successfully decoded bucket has no duplicate key internally.
private theorem flattened {tree groups} (matched : Matches Group tree groups)
    (distinct : (tree.map Prod.fst).Nodup) : (groups.flatten.map Prod.fst).Nodup := by
  induction matched with
  | nil => simp
  | @cons edge group tree groups one more ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rw [List.flatten_cons,List.map_append,List.nodup_append]
    refine ⟨one.1,ih distinct.2,?_⟩
    intro k hit
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp hit
    rintro _ elsewhere rfl
    obtain ⟨q,other,eq⟩ := List.mem_map.mp elsewhere
    obtain ⟨items,mem,found⟩ := List.mem_flatten.mp other
    obtain ⟨e,edgeMem,info⟩ := more.right items mem
    have same := info.2.1 q found
    rw [eq,one.2.1 p inside] at same
    exact distinct.1 (List.mem_map.mpr ⟨e,edgeMem,same.symm⟩)

theorem listing_shape {v : View} {f root out}
    (ok : Probe.inspect f (v.entries root) = .ok out) :
    out.Pairwise (fun a b => a.1 < b.1) ∧ (out.map Prod.fst).Nodup ∧ ∀ p ∈ out, FieldPair p := by
  obtain ⟨s,read,tail⟩ := Probe.sequence ok
  obtain ⟨groups,each,done⟩ := Probe.sequence tail
  cases done
  have keys := (snapshot_inverse (read_parent read).2.2.2).2.2.keys
  have matched : Matches Group s.tree groups := by
    clear ok tail keys read
    generalize s.tree = tree at each ⊢
    induction tree generalizing groups with
    | nil => cases each; exact .nil
    | cons edge more ih =>
      rw [List.mapM_cons] at each
      obtain ⟨items,one,rest⟩ := Probe.sequence each
      obtain ⟨others,tail,result⟩ := Probe.sequence rest
      cases result
      obtain ⟨entries,loaded,checks⟩ := Probe.sequence one
      obtain ⟨⟨⟩,_,r⟩ := Probe.sequence checks
      cases r
      obtain ⟨_,checked,_,slots⟩ := bucket_link loaded
      obtain ⟨_,_,parsed⟩ := Probe.sequence loaded
      rw [Probe.inspect_lift] at parsed
      exact .cons ⟨checked.keys,slots,fields (ordered_bucket parsed)⟩ (ih others tail)
  have sorted := sorted_keys Prod.fst (flattened matched keys)
  refine ⟨sorted,strict_keys sorted,?_⟩
  intro p mem
  obtain ⟨group,present,inside⟩ := List.mem_flatten.mp (List.mem_mergeSort.mp mem)
  obtain ⟨_,_,info⟩ := matched.right group present
  exact info.2.2 p inside

end Tig
