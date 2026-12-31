import EveryPath

namespace Tig

theorem Matches.left {α β} {rel : α → β → Prop} {xs ys} (pairs : Matches rel xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, rel x y := by
  induction pairs with
  | nil => simp
  | @cons a b xs ys one _ ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | old
    · exact ⟨b,.head _,one⟩
    · obtain ⟨y,mem,r⟩ := ih x old
      exact ⟨y,.tail _ mem,r⟩

theorem Matches.right {α β} {rel : α → β → Prop} {xs ys} (pairs : Matches rel xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, rel x y := by
  induction pairs with
  | nil => simp
  | @cons a b xs ys one _ ih =>
    intro y h
    rcases List.mem_cons.mp h with rfl | old
    · exact ⟨a,.head _,one⟩
    · obtain ⟨x,mem,r⟩ := ih y old
      exact ⟨x,.tail _ mem,r⟩

-- Flattening and sorting reflect every member in either direction.
theorem listing_exact {f v key out s path value}
    (h : Probe.inspect f (View.entries v key) = .ok out)
    (auth : Authenticated f key s) (atPath : OriginalAt f s.tree path value)
    (inj : Function.Injective utf8) (limit : BoundedObjects f) (id : String) :
    (path,id) ∈ out ↔ value = some id := by
  obtain ⟨r,groups,root,rfl,rel⟩ := listing h
  have eq := auth.same (read_parent root).2
  subst r
  have keys := (snapshot_inverse auth.2.2).2.2.keys
  rw [sortedByKey,List.mem_mergeSort]
  constructor
  · intro inside
    obtain ⟨group,mem,hit⟩ := List.mem_flatten.mp inside
    obtain ⟨⟨tag,b⟩,edge,back,slots,_⟩ := rel.right group mem
    have same : slot path = tag := slots (path,id) hit
    subst tag
    have found := member_lookup keys edge
    rcases atPath with ⟨absent,_⟩ | ⟨k,items,which,obj,read,lookup⟩
    · rw [absent] at found; contradiction
    · have eq := Option.some.inj (which.symm.trans found)
      subst k
      have sameItems := bucket_equal inj (obj.unique back) (obj.size limit)
      subst group
      exact lookup.symm.trans (member_lookup (bucket_inverse read).2.1.keys hit)
  · intro eq
    subst value
    rcases atPath with ⟨_,bad⟩ | ⟨k,items,which,obj,_,lookup⟩
    · contradiction
    · obtain ⟨group,mem,back,_⟩ := rel.left _ (lookup_member which)
      have sameItems := bucket_equal inj (obj.unique back) (obj.size limit)
      subst group
      exact List.mem_flatten.mpr ⟨items,mem,lookup_member lookup⟩

theorem listing_lookup {f v key out s path value}
    (h : Probe.inspect f (View.entries v key) = .ok out)
    (auth : Authenticated f key s) (atPath : OriginalAt f s.tree path value)
    (inj : Function.Injective utf8) (limit : BoundedObjects f) :
    out.lookup path = value := by
  cases lookup : out.lookup path with
  | some id => exact ((listing_exact h auth atPath inj limit id).mp (lookup_member lookup)).symm
  | none =>
    cases value with
    | none => rfl
    | some id =>
      have mem := (listing_exact h auth atPath inj limit id).mpr rfl
      exact False.elim (bne_iff_ne.mp (List.lookup_eq_none_iff.mp lookup _ mem) rfl)

-- The same payload, including deletion, drives cat and the comparison
-- performed by the three-way merge. No prior successful lookup is required.
theorem listed_payload {f v key out} (closed : ClosedLog f (View.log v))
    (h : Probe.inspect f (View.entries v key) = .ok out)
    (inj : Function.Injective utf8) (limit : BoundedObjects f) (path : String) :
    ∃ s data, Authenticated f key s ∧ TreeBacked f key ∧ ValueAt f s path data ∧
      out.lookup path = data.map blobKey ∧
      Probe.inspect f (v.cat key path) = expectedRead data := by
  obtain ⟨s,_,root,_⟩ := listing h
  obtain ⟨pub,auth⟩ := read_parent root
  have tree := closed.published pub
  obtain ⟨data,atPath,stored⟩ := tree.value auth path
  exact ⟨s,data,auth,tree,⟨atPath,stored⟩,listing_lookup h auth atPath inj limit,
    atPath.located.query auth tree stored inj limit (.refl _) pub⟩

end Tig
