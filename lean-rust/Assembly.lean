import Rejection

namespace Tig

-- Filtering to the chosen slot retains the final operation at this path.
private theorem last_in_slot (changes : Changes) (path : String) :
    (changes.filter (fun e => slot e.1 == slot path)).reverse.lookup path =
      changes.reverse.lookup path := by
  induction changes with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨k,v⟩ := pair
    by_cases same : slot k = slot path
    · simp [same,List.lookup_append,ih]
    · have diff : path ≠ k := fun eq => same (congrArg slot eq.symm)
      cases h : tail.reverse.lookup path <;>
        simp [same,List.lookup_append,ih,List.lookup,beq_eq_false_iff_ne.mpr diff,h]

private theorem map_pairs {α β} {f : α → Result β} {xs ys}
    (ok : List.mapM f xs = .ok ys) :
    (∀ a ∈ xs, ∃ b ∈ ys, f a = .ok b) ∧ (∀ b ∈ ys, ∃ a ∈ xs, f a = .ok b) := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x tail ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,rest⟩ := result_step ok
    obtain ⟨bs,more,done⟩ := result_step rest
    cases done
    obtain ⟨forth,back⟩ := ih more
    constructor
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | inside
      · exact ⟨_,.head _,one⟩
      obtain ⟨b,h,e⟩ := forth a inside
      exact ⟨b,List.mem_cons_of_mem _ h,e⟩
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | inside
      · exact ⟨_,.head _,one⟩
      obtain ⟨a,h,e⟩ := back b inside
      exact ⟨a,List.mem_cons_of_mem _ h,e⟩

-- Slot routing for every output of rebuild, including retained paths.
-- This does not require the edits to have distinct keys.
def Aligned (dirty : Dirty) :=
  ∀ part ∈ dirty, ∀ item ∈ part.2, slot item.1 = part.1

private theorem slot_edits {tag items edits out}
    (prior : ∀ p ∈ (items : Entries), slot p.1 = tag)
    (routed : ∀ e ∈ (edits : Changes), slot e.1 = tag)
    (done : applyChanges items edits = .ok out) :
    ∀ p ∈ out, slot p.1 = tag := by
  induction edits generalizing items with
  | nil => cases done; exact prior
  | cons pair tail ih =>
    rcases pair with ⟨path,value⟩
    rw [applyChanges] at done
    split at done
    · contradiction
    · apply ih _ (fun e mem => routed e (List.mem_cons_of_mem _ mem)) done
      intro p mem
      cases value with
      | none => exact prior p (List.mem_filter.mp mem).1
      | some id =>
        rcases List.mem_cons.mp mem with rfl | rest
        · exact routed (path,some id) (.head _)
        · exact prior p (List.mem_filter.mp rest).1

theorem rebuilt_slots {tree inputs changes dirty}
    (ok : rebuild tree inputs changes = .ok dirty) : Aligned dirty := by
  unfold rebuild at ok
  split at ok
  · contradiction
  · simp only [pure_bind] at ok
    obtain ⟨_,read,done⟩ := result_step ok
    intro part mem
    obtain ⟨base,inside,applyOK⟩ := (map_pairs done).2 _ mem
    obtain ⟨entries,applied,eq⟩ := result_step applyOK
    cases eq
    obtain ⟨tag,_,decode⟩ := (map_pairs read).2 _ inside
    obtain ⟨items,loaded,eq⟩ := result_step decode
    cases eq
    have old : ∀ p ∈ items, slot p.1 = tag := by
      unfold original at loaded
      split at loaded
      · split at loaded
        · obtain ⟨_,_,parsed⟩ := result_step loaded
          exact (bucket_inverse parsed).2.2.2
        · contradiction
      · cases loaded; simp
    intro p hp
    exact slot_edits old (fun e h => eq_of_beq (List.mem_filter.mp h).2)
      applied p (List.mem_mergeSort.mp hp)

theorem rebuilt_last {tree inputs changes dirty path id}
    (last : List.lookup path (List.reverse (changes : Changes)) = some id)
    (ok : rebuild tree inputs changes = .ok dirty) : Touches dirty path id := by
  have mem := List.mem_reverse.mp (lookup_member last)
  unfold rebuild at ok
  split at ok
  · contradiction
  · simp only [pure_bind] at ok
    obtain ⟨originals,read,done⟩ := result_step ok
    constructor
    · have tag : slot path ∈ unique (changes.map fun e => slot e.1) :=
        Audit.retained (List.mem_map.mpr ⟨(path,id),mem,rfl⟩)
      obtain ⟨part,inside,decode⟩ := (map_pairs read).1 _ tag
      obtain ⟨_,_,eq⟩ := result_step decode
      cases eq
      obtain ⟨p,h,applied⟩ := (map_pairs done).1 _ inside
      obtain ⟨_,_,eq⟩ := result_step applied
      cases eq
      exact List.mem_map.mpr ⟨_,h,rfl⟩
    · intro part inside same
      obtain ⟨base,_,applyOK⟩ := (map_pairs done).2 _ inside
      obtain ⟨entries,applied,eq⟩ := result_step applyOK
      cases eq
      change slot path = base.1 at same
      have effect : entries.lookup path = id := by
        rw [all_effects applied,← same,last_in_slot,last]
        rfl
      cases id with
      | some key => exact List.mem_mergeSort.mpr (lookup_member effect)
      | none =>
        intro item found
        exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp effect item (List.mem_mergeSort.mp found))

private theorem decoded_location {f key s path id}
    (closed : TreeBacked f key) (auth : Authenticated f key s)
    (loc : Located f s.tree path id)
    (inj : Function.Injective utf8) (limit : BoundedObjects f) :
    OriginalAt f s.tree path id := by
  obtain ⟨other,a,edges⟩ := closed
  have eq := a.same auth
  subst other
  rcases loc with missing | ⟨b,items,edge,obj,hit⟩
  · exact .inl missing
  · obtain ⟨xs,raw,decode,_⟩ := edges (slot path,b) (lookup_member edge)
    have same := bucket_equal inj (raw.unique obj) (raw.size limit)
    subst xs
    refine .inr ⟨b,items,edge,obj,decode,?_⟩
    cases id with
    | none => exact List.lookup_eq_none_iff.mpr fun p mem => bne_iff_ne.mpr (hit p mem)
    | some => exact member_lookup (bucket_inverse decode).2.1.keys hit

-- A successful internal edit may contain repeated keys. This says nothing
-- about success of a sequence that tried to delete an absent path.
theorem assembled {f v name expected incoming g batch changes p}
    (fresh : Fresh f batch) (parent : TreeBacked f expected)
    (ok : Probe.inspect f (View.edit v name expected incoming g batch changes) = .ok p)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch)) :
    Authenticated (overlay f p.batch) p.row.next p.target ∧
      ∃ s, Authenticated f expected s ∧ ∀ path, ∃ old,
        OriginalAt f s.tree path old ∧ OriginalAt (overlay f p.batch) p.target.tree path
          ((changes.reverse.lookup path).getD old) := by
  obtain ⟨s,root,_⟩ := Probe.sequence ok
  have auth := (read_parent root).2
  obtain ⟨closed,_,target,_⟩ := edit_closed fresh parent ok inj limit
  refine ⟨target,s,auth,?_⟩
  intro path
  obtain ⟨data,prior,_⟩ := parent.value auth path
  refine ⟨_,prior,decoded_location closed target ?_ inj limit⟩
  cases hit : changes.reverse.lookup path with
  | some id =>
    change Located _ _ path id
    apply edit_from_slots fresh parent ok inj limit
    intro old inputs dirty _ _ rebuilt
    obtain ⟨touched,all⟩ := rebuilt_last hit rebuilt
    exact ⟨all,fun no => False.elim (no touched)⟩
  | none =>
    apply edit_retains fresh parent ok inj limit auth prior
    intro mem
    obtain ⟨pair,member,eq⟩ := List.mem_map.mp mem
    exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp hit pair (List.mem_reverse.mpr member)) eq.symm

end Tig
