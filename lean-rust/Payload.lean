import Admission

namespace Tig

def blobKey (bs : Bytes) := address (tagged "blob" bs)

-- Track deletes and arbitrary binary payloads through the actual stager,
-- including the case where a file is already present in an earlier layer.
theorem staged_values {f edits b after changes} (fresh : Fresh f b)
    (ok : Probe.inspect f (stagePatch b edits) = .ok (changes,after)) :
    ∀ kv ∈ edits, (kv.1,kv.2.map blobKey) ∈ changes ∧
      ∀ bytes, kv.2 = some bytes → Backed (overlay f after) [] (blobKey bytes) (tagged "blob" bytes) := by
  induction edits generalizing b changes with
  | nil => simp
  | cons pair tail ih =>
    rcases pair with ⟨path,_ | data⟩
    · rw [stagePatch] at ok
      obtain ⟨⟨more,writes⟩,rest,done⟩ := Probe.sequence ok
      cases done
      intro kv mem
      rcases List.mem_cons.mp mem with rfl | old
      · simp
      · exact (ih fresh rest kv old).imp_left (List.mem_cons_of_mem _)
    · rw [stagePatch] at ok
      obtain ⟨⟨id,b'⟩,first,part⟩ := Probe.sequence ok
      obtain ⟨⟨more,writes⟩,rest,done⟩ := Probe.sequence part
      cases done
      obtain ⟨rfl,new,_,obj⟩ := reserved fresh first
      intro kv mem
      rcases List.mem_cons.mp mem with rfl | old
      · refine ⟨List.mem_cons_self,?_⟩
        intro bytes eq
        cases eq
        obtain ⟨final,sub,_⟩ := patch_fresh new rest
        exact (final.grows sub).backed obj.flush
      · exact (ih new rest kv old).imp_left (List.mem_cons_of_mem _)

theorem result_step {α β} {x : Result α} {k : α → Result β} {z}
    (ok : (x >>= k) = .ok z) : ∃ a, x = .ok a ∧ k a = .ok z := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private theorem mapped {α β} {f : α → Result β} {xs ys} {a}
    (ok : List.mapM f xs = .ok ys) (mem : a ∈ xs) :
    ∃ b ∈ ys, f a = .ok b := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x tail ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,rest⟩ := result_step ok
    obtain ⟨bs,more,done⟩ := result_step rest
    cases done
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨y,.head _,one⟩
    · obtain ⟨b,h,e⟩ := ih more inside
      exact ⟨b,List.mem_cons_of_mem _ h,e⟩

private theorem source {α β} {f : α → Result β} {xs ys} {b}
    (ok : List.mapM f xs = .ok ys) (mem : b ∈ ys) : ∃ a ∈ xs, f a = .ok b := by
  induction xs generalizing ys with
  | nil => cases ok; contradiction
  | cons x tail ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,rest⟩ := result_step ok
    obtain ⟨bs,more,done⟩ := result_step rest
    cases done
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨x,.head _,one⟩
    · obtain ⟨a,mem,h⟩ := ih more inside
      exact ⟨a,List.mem_cons_of_mem _ mem,h⟩

def Effect (items : Entries) (path : String) : Option String → Prop
  | some id => (path,id) ∈ items
  | none => ∀ item ∈ items, path ≠ item.1

def Touches (dirty : Dirty) (path : String) (id : Option String) :=
  slot path ∈ dirty.map Prod.fst ∧
  ∀ part ∈ dirty, slot path = part.1 → Effect part.2 path id

-- Every dirty bucket for the touched slot has the requested effect. A
-- path may share its slot with any number of other edits, including deletes.
theorem rebuilt_values {tree inputs changes dirty path id}
    (keys : (List.map Prod.fst changes).Nodup) (mem : (path,id) ∈ changes)
    (ok : rebuild tree inputs changes = .ok dirty) : Touches dirty path id := by
  unfold rebuild at ok
  split at ok
  · contradiction
  · simp only [pure_bind] at ok
    obtain ⟨originals,read,done⟩ := result_step ok
    constructor
    · have tag : slot path ∈ unique (changes.map fun e => slot e.1) :=
        Audit.retained (List.mem_map.mpr ⟨(path,id),mem,rfl⟩)
      obtain ⟨part,inside,decode⟩ := mapped read tag
      obtain ⟨_,_,eq⟩ := result_step decode
      cases eq
      obtain ⟨p,h,applied⟩ := mapped done inside
      obtain ⟨_,_,eq⟩ := result_step applied
      cases eq
      exact List.mem_map.mpr ⟨_,h,rfl⟩
    · intro part inside same
      obtain ⟨base,_,applyOK⟩ := source done inside
      obtain ⟨entries,applied,eq⟩ := result_step applyOK
      cases eq
      let edits := changes.filter fun e => slot e.1 == base.1
      have subset : edits.Sublist changes := List.filter_sublist
      have kept : (path,id) ∈ edits := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr same⟩
      have order : (edits.reverse.map Prod.fst).Nodup := by
        rw [List.map_reverse]
        exact (List.reverse_perm _).nodup_iff.mpr (keys.sublist (subset.map _))
      have effect : entries.lookup path = id := by
        rw [all_effects applied,member_lookup order (List.mem_reverse.mpr kept)]
        rfl
      cases id with
      | some key => exact List.mem_mergeSort.mpr (lookup_member effect)
      | none =>
        intro item found
        exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp effect item (List.mem_mergeSort.mp found))

-- The reconstruction reads the old slot before applying only its own edits.
-- If no edit names path, sorting cannot change its value or its absence.
theorem rebuilt_retains {tree inputs changes dirty path id}
    (untouched : path ∉ List.map Prod.fst changes)
    (prior : ∀ items, original tree inputs (slot path) = .ok items → items.lookup path = id)
    (ok : rebuild tree inputs changes = .ok dirty) :
    ∀ part ∈ dirty, slot path = part.1 → Effect part.2 path id := by
  unfold rebuild at ok
  split at ok
  · contradiction
  · simp only [pure_bind] at ok
    obtain ⟨originals,read,done⟩ := result_step ok
    intro part inside same
    obtain ⟨base,member,applyOK⟩ := source done inside
    obtain ⟨entries,applied,eq⟩ := result_step applyOK
    cases eq
    obtain ⟨tag,_,found⟩ := source read member
    obtain ⟨items,orig,eq⟩ := result_step found
    cases eq
    change slot path = tag at same
    subst tag
    let edits := changes.filter fun e => slot e.1 == slot path
    have absent : edits.reverse.lookup path = none := by
      apply List.lookup_eq_none_iff.mpr
      intro kv mem
      exact bne_iff_ne.mpr fun eq => untouched
        (List.mem_map.mpr ⟨kv,(List.mem_filter.mp (List.mem_reverse.mp mem)).1,eq.symm⟩)
    have effect : entries.lookup path = id := by
      rw [all_effects applied,absent]
      exact prior items orig
    cases id with
    | some key => exact List.mem_mergeSort.mpr (lookup_member effect)
    | none =>
      intro item mem
      exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp effect item (List.mem_mergeSort.mp mem))

end Tig
