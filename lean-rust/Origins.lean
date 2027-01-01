import Production
import References

namespace Tig.Probe

-- Dirty contains one (slot, entries) pair per affected slot. Empty
-- entries remove an edge and produce no bytes. The address and bytes
-- of every other output are fixed by the builder.
def Outputs (P : String → Entries → String → Prop) (xs : Dirty) :=
  ∀ tag items, (tag,items) ∈ xs → items ≠ [] → P tag items (address (bucket items))

theorem Outputs.split {P xs tag items} (ne : items ≠ [])
    (all : Outputs P (xs ++ [(tag,items)])) :
    Outputs P xs ∧ P tag items (address (bucket items)) :=
  ⟨fun k m h => all k m (List.mem_append_left _ h),all tag items (by simp) ne⟩

theorem Outputs.cons {P xs tag items} (ne : items ≠ []) :
    Outputs P ((tag,items)::xs) ↔ P tag items (address (bucket items)) ∧ Outputs P xs := by
  refine ⟨fun all => ⟨all _ _ (.head _) ne,fun k m h => all k m (.tail _ h)⟩,?_⟩
  rintro ⟨head,rest⟩ k m h live
  rcases List.mem_cons.mp h with eq | tail
  · cases eq; exact head
  · exact rest _ _ tail live

theorem Outputs.erase {P xs tag} : Outputs P ((tag,[])::xs) ↔ Outputs P xs := by
  refine ⟨fun all k m h => all k m (.tail _ h),?_⟩
  intro rest k m h ne
  rcases List.mem_cons.mp h with eq | tail
  · cases eq; contradiction
  · exact rest _ _ tail ne

theorem maps (p : Option Entries) {goal : Prop} (absent : p = none → goal)
    (empty : p = some [] → goal) (present : ∀ x xs, p = some (x::xs) → goal) : goal := by
  cases p with
  | none => exact absent rfl
  | some xs => cases xs with
    | nil => exact empty rfl
    | cons x xs => exact present x xs rfl

theorem inserted_edge {P : String × String → Prop} {tree tag key}
    (hit : P (tag,key)) (old : ∀ e ∈ tree, P e) :
    ∀ e ∈ setPath tree tag (some key), P e := by
  intro e h
  rcases List.mem_cons.mp h with rfl | tail
  · exact hit
  · exact old _ (List.mem_filter.mp tail).1

-- The final tree only contains inherited edges and the emitted buckets.
-- No sorting or uniqueness hypothesis is needed to propagate a property.
theorem Saved.assembled {P : String × String → Prop} {dir tree b dirty t final last}
    (made : Saved dir tree b dirty t final last)
    (outputs : Outputs (fun tag _ id => P (tag,id)) dirty)
    (initial : ∀ e ∈ tree, P e) : ∀ e ∈ final, P e := by
  induction made with
  | nil => exact initial
  | erase _ ih =>
    exact ih (Outputs.erase.mp outputs) (fun e h => initial e (List.mem_filter.mp h).1)
  | put ne _ ran _ ih =>
    obtain ⟨head,tail⟩ := (Outputs.cons ne).mp outputs
    have hash := (Numbered.Trial.proposed ran).1
    dsimp only at hash
    exact ih tail (inserted_edge (by rw [hash]; exact head) initial)

private theorem projected {α β} {xs : List α} {ys : List β} {f : α → Result β}
    (a : α → String) (b : β → String)
    (same : ∀ x y, f x = .ok y → b y = a x)
    (ok : xs.mapM f = .ok ys) : ys.map b = xs.map a := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,step,rest⟩ := result_step ok
    obtain ⟨tail,more,done⟩ := result_step rest
    cases done
    rw [List.map_cons,List.map_cons,same _ _ step,ih more]

theorem dirty_tags {tree inputs changes dirty} (ok : rebuild tree inputs changes = .ok dirty) :
    dirty.map Prod.fst = unique (changes.map fun e => slot e.1) := by
  unfold rebuild at ok
  split at ok
  · contradiction
  simp only [pure_bind] at ok
  obtain ⟨_,read,done⟩ := result_step ok
  rw [projected Prod.fst Prod.fst _ done,projected id Prod.fst _ read,List.map_id]
  all_goals
    intro x y made
    obtain ⟨_,_,eq⟩ := result_step made
    cases eq
    rfl

theorem Saved.untouched {dir tree b dirty t final last tag}
    (made : Saved dir tree b dirty t final last) (outside : tag ∉ dirty.map Prod.fst) :
    final.lookup tag = tree.lookup tag := by
  induction made with
  | nil => rfl
  | erase _ ih | put _ _ _ _ ih =>
    rw [List.map_cons,List.mem_cons,not_or] at outside
    rw [ih outside.2,set_effect,if_neg outside.1]

def Retained (tree : Entries) (tag : String) (_ : Entries) (id : String) :=
  tree.lookup tag = some id

theorem Saved.retained {dir tree b dirty t final last}
    (made : Saved dir tree b dirty t final last) (distinct : (dirty.map Prod.fst).Nodup) :
    Outputs (Retained final) dirty := by
  induction made with
  | nil => simp [Outputs]
  | erase _ ih => exact Outputs.erase.mpr (ih (List.nodup_cons.mp distinct).2)
  | put ne _ ran rest ih =>
    obtain ⟨outside,unique⟩ := List.nodup_cons.mp distinct
    refine (Outputs.cons ne).mpr ⟨?_,ih unique⟩
    unfold Retained
    rw [rest.untouched outside,set_effect,if_pos rfl]
    exact congrArg some (Numbered.Trial.proposed ran).1

theorem retained {dir tree b dirty t final last inputs changes}
    (built : rebuild tree inputs changes = .ok dirty)
    (made : Saved dir tree b dirty t final last) :
    Outputs (Retained final) dirty ∧
      Outputs (fun tag _ id => (tag,id) ∈ sortedByKey final) dirty := by
  have kept := made.retained (by
    rw [dirty_tags built]
    exact (unique_exact _).1.imp (fun h => String.ne_of_lt h))
  refine ⟨kept,fun tag m h ne => ?_⟩
  exact (List.mergeSort_perm _ _).mem_iff.mpr (lookup_member (kept tag m h ne))

end Tig.Probe
