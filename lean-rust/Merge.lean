import Ancestry
import Edit

namespace Tig

def decision (b x y : Entries) (path : String) :=
  merge (b.lookup path) (x.lookup path) (y.lookup path)

def domain (b x y : Entries) :=
  (Std.TreeSet.ofList ((b ++ x ++ y).map Prod.fst)).toList

def delta (b x y : Entries) (path : String) : Option (String × Option String) := do
  let value ← decision b x y path
  if value == x.lookup path then none else some (path,value)

def plan (b x y : Entries) : Result Changes :=
  let keys := domain b x y
  if keys.all (fun k => (decision b x y k).isSome) then
    .ok (keys.filterMap (delta b x y))
  else .error "conflict"

theorem outside {b x y k} (absent : k ∉ domain b x y) :
    decision b x y k = some (x.lookup k) := by
  simp [domain] at absent
  have empty : b.lookup k = none ∧ x.lookup k = none ∧ y.lookup k = none := by
    simp [List.lookup_eq_none_iff]
    grind
  simp [decision,empty.1,empty.2.1,empty.2.2,merge,resolve]

theorem plan_conflict (b x y : Entries) :
    plan b x y = .error "conflict" ↔ ∃ k, x.lookup k ≠ b.lookup k ∧
      y.lookup k ≠ b.lookup k ∧ x.lookup k ≠ y.lookup k := by
  simp only [← divergent]
  simp only [plan]
  split
  · next valid =>
    simp only [reduceCtorEq, false_iff, not_exists]
    intro k
    by_cases h : k ∈ domain b x y
    · exact Option.isSome_iff_ne_none.mp (List.all_eq_true.mp valid k h)
    · exact Option.isSome_iff_ne_none.mp (by rw [show merge _ _ _ = _ from outside h]; rfl)
  · next invalid =>
    simp at invalid
    obtain ⟨k,_,bad⟩ := invalid
    exact iff_of_true rfl ⟨k,bad⟩

theorem delta_effect (b x y : Entries) (keys : List String) (k : String) :
    ((keys.filterMap (delta b x y)).lookup k).getD (x.lookup k) =
    if k ∈ keys then (decision b x y k).getD (x.lookup k) else x.lookup k := by
  induction keys with
  | nil => simp
  | cons a tail ih =>
    by_cases h : k = a
    · subst a
      cases eq : decision b x y k with
      | none =>
        have skip : delta b x y k = none := by simp [delta,eq]
        simp [skip,ih,eq]
      | some z =>
        by_cases same : z = x.lookup k
        · have skip : delta b x y k = none := by simp [delta,eq,same]
          simp [skip,ih,eq,same]
        · have add : delta b x y k = some (k,z) := by simp [delta,eq,same]
          simp [add]
    · have diff : ∀ p, delta b x y a = some p → k ≠ p.1 := by
        intro p ok
        unfold delta at ok
        cases eq : decision b x y a <;> simp [eq] at ok
        grind
      cases eq : delta b x y a with
      | none => simp [eq,h,ih]
      | some p => simp [eq,List.lookup,beq_eq_false_iff_ne.mpr (diff p eq),ih,h]

theorem plan_effect {b x y changes} (ok : plan b x y = .ok changes) (k : String) :
    decision b x y k = some ((changes.reverse.lookup k).getD (x.lookup k)) := by
  simp only [plan] at ok
  split at ok
  · next valid =>
    cases ok
    rw [← List.filterMap_reverse,delta_effect]
    simp only [List.mem_reverse]
    split
    · next inside =>
      obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp valid k inside)
      simp [h]
    · next absent => exact outside absent
  · contradiction

def View.mergeInto (v : View) (name expected incoming : String) (required : Option String) :
    Probe Proposal := do
  v.expect name expected
  if required.any (fun id => !hexWord 64 id) then .fail "invalid required ID"
  let shared ← Probe.lift (base v.log expected incoming)
  let b ← v.entries shared
  let x ← v.entries expected
  let y ← v.entries incoming
  let changes ← Probe.lift (plan b x y)
  v.edit name expected incoming required [] changes

end Tig
