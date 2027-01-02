import Origins
import Assembly

namespace Tig.PathEffects

theorem equal_bytes {x y : Bytes} (eq : (x == y) = true) : x = y := eq_of_beq eq

def Sorted {α : Type} (xs : List (String × α)) := xs.Pairwise (fun a b => a.1 < b.1)

theorem before_all {α : Type} {a b : String} {xs : List (String × α)} (lt : a < b)
    (earlier : ∀ p ∈ xs, b < p.1) : ∀ p ∈ xs, a < p.1 :=
  fun p h => String.lt_trans lt (earlier p h)

theorem lookup_covered {α : Type} {P : String → α → Prop} {xs : List (String × α)}
    (all : ∀ p ∈ xs, P p.1 p.2) {q} (found : (xs.lookup q).isSome = true) :
    ∃ id, xs.lookup q = some id ∧ P q id := by
  cases h : xs.lookup q with
  | none => rw [h] at found; contradiction
  | some id => exact ⟨id,rfl,all _ (lookup_member h)⟩

-- The executable normalizes once per bucket. Use the same removal and
-- optional insertion for a normalized map at any intermediate step.
def change {α : Type} (xs : List (String × α)) (key : String) (value : Option α) :=
  let rest := xs.filter fun x => x.1 != key
  match value with
  | none => rest
  | some v => (key,v)::rest

theorem change_eq (xs : Entries) (k v) : change xs k v = setPath xs k v := by
  cases v <;> rfl

theorem distinct {α : Type} {xs : List (String × α)} (ok : (xs.map Prod.fst).Nodup)
    (k v) : ((change xs k v).map Prod.fst).Nodup := by
  have rest : ((xs.filter fun x => x.1 != k).map Prod.fst).Nodup :=
    ok.sublist ((List.filter_sublist).map _)
  cases v with
  | none => exact rest
  | some value =>
    apply List.nodup_cons.mpr
    refine ⟨?_,rest⟩
    intro mem
    obtain ⟨p,h,eq⟩ := List.mem_map.mp mem
    exact (bne_iff_ne.mp (List.mem_filter.mp h).2) eq

theorem keys {α : Type} {xs : List (String × α)} (ok : Sorted xs) :
    (xs.map Prod.fst).Nodup :=
  List.pairwise_map.mpr (ok.imp (fun lt => String.ne_of_lt lt))

def alter {α : Type} (xs : List (String × α)) (k : String) (v : Option α) :=
  sortedByKey (change xs k v)

theorem sorted_alter {α : Type} {xs : List (String × α)} (ok : Sorted xs) (k v) :
    Sorted (alter xs k v) := sorted_keys Prod.fst (distinct (keys ok) k v)

theorem sorted_put {xs : Entries} (ok : Sorted xs) (k id) :
    Sorted (sortedByKey (setPath xs k (some id))) := sorted_alter ok k (some id)

theorem normalize {α : Type} {xs : List (String × α)} (ok : (xs.map Prod.fst).Nodup)
    (q : String) : (sortedByKey xs).lookup q = xs.lookup q := by
  cases h : xs.lookup q with
  | none =>
    exact List.lookup_eq_none_iff.mpr fun p mem =>
      List.lookup_eq_none_iff.mp h p (List.mem_mergeSort.mp mem)
  | some v =>
    exact member_lookup (keys (sorted_keys Prod.fst ok)) (List.mem_mergeSort.mpr (lookup_member h))

theorem one_edit {xs : Entries} (ok : Sorted xs) (k v q) :
    (alter xs k v).lookup q = if q = k then v else xs.lookup q :=
  (normalize (distinct (keys ok) k v) q).trans (by rw [change_eq,set_effect])

def effect (q : String) (prior : Option String) (edits : Changes) :=
  (edits.reverse.lookup q).getD prior

theorem applied {old edits result} (ok : Sorted old) (run : applyChanges old edits = .ok result) :
    Sorted (sortedByKey result) ∧
    ∀ q, (sortedByKey result).lookup q = effect q (old.lookup q) edits := by
  have fresh : (result.map Prod.fst).Nodup := by
    have start := keys ok
    clear ok
    induction edits generalizing old with
    | nil => cases run; exact start
    | cons pair tail ih =>
      obtain ⟨k,v⟩ := pair
      rw [applyChanges] at run
      split at run
      · contradiction
      · exact ih run (by rw [← change_eq]; exact distinct start k v)
  exact ⟨sorted_keys _ fresh,fun q => (normalize fresh q).trans (all_effects run q)⟩

theorem selected {edits : Changes} (nodup : (edits.map Prod.fst).Nodup) (q prior) :
    effect q prior edits = (edits.lookup q).getD prior := by
  unfold effect
  have same : edits.reverse.lookup q = edits.lookup q := by
    cases h : edits.lookup q with
    | none => exact List.lookup_eq_none_iff.mpr fun p mem =>
        List.lookup_eq_none_iff.mp h p (List.mem_reverse.mp mem)
    | some v =>
      have rev : (edits.reverse.map Prod.fst).Nodup := by
        rw [List.map_reverse]
        exact (List.reverse_perm _).nodup_iff.mpr nodup
      exact member_lookup rev (List.mem_reverse.mpr (lookup_member h))
  rw [same]

-- A routed path sees the same sequence of its own edits. This remains
-- true when a repeated key is deleted, inserted or changed again.
theorem routing (changes : Changes) :
    (unique (changes.map fun p => slot p.1)).Pairwise (· < ·) ∧
    ∀ q prior, effect q prior (changes.filter fun e => slot e.1 == slot q) =
      effect q prior changes := by
  refine ⟨(unique_exact _).1,fun q prior => ?_⟩
  have same : (changes.filter (fun e => slot e.1 == slot q)).reverse.lookup q =
      changes.reverse.lookup q := by
    induction changes with
    | nil => rfl
    | cons pair tail ih =>
      obtain ⟨k,v⟩ := pair
      by_cases hit : slot k = slot q
      · simp [hit,List.lookup_append,ih]
      · have diff : q ≠ k := fun eq => hit (congrArg slot eq.symm)
        cases h : tail.reverse.lookup q <;>
          simp [hit,List.lookup_append,ih,List.lookup,beq_eq_false_iff_ne.mpr diff,h]
  rw [effect,same]; rfl

theorem routed {tree inputs changes dirty} (done : rebuild tree inputs changes = .ok dirty) :
    Sorted dirty ∧ ∀ q prior, effect q prior (changes.filter fun e => slot e.1 == slot q) =
      effect q prior changes := by
  have tags := (routing changes).1
  rw [← Probe.dirty_tags done] at tags
  exact ⟨List.pairwise_map.mp tags,(routing changes).2⟩

def value (q : String) (old : Entries) (edits : Changes) :=
  match applyChanges old edits with
  | .error _ => effect q (old.lookup q) edits
  | .ok result => result.lookup q

theorem value_at (q old edits) : value q old edits = effect q (old.lookup q) edits := by
  unfold value
  cases h : applyChanges old edits with
  | error => rfl
  | ok => exact all_effects h q

-- Internal edit sequences can repeat a key even though parsePatch
-- rejects duplicates at the public JSON boundary.
#guard effect "q" none [("q",some "first"),("q",none)] == none
#guard effect "q" (some "old") [("q",none),("q",some "new")] == some "new"

end Tig.PathEffects
