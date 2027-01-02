import Query
import EarlierLinks

namespace Tig.BuiltValues
open Query PathEffects

-- The Lean builder consumes buckets after applying local edits. Keep
-- an observation through *each* intermediate root, including deletes.
def run (q : String) (v : Option String) : Dirty → Option String
  | [] => v
  | (tag,items)::rest => run q (if slot q = tag then items.lookup q else v) rest

theorem steps {f dir tree b dirty t final last out}
    (made : Probe.Saved dir tree b dirty t final last)
    (stored : Probe.Outputs (Probe.SavedAt f) (out ++ dirty)) :
    Probe.Outputs (Probe.SavedAt f) out ∧
    ∀ q v, Reads f q (tree.lookup (slot q)) v →
      Reads f q (final.lookup (slot q)) (run q v dirty) := by
  refine ⟨fun k m h => stored k m (List.mem_append_left _ h),?_⟩
  have saved : Probe.Outputs (Probe.SavedAt f) dirty :=
    fun k m h => stored k m (List.mem_append_right _ h)
  clear stored
  induction made with
  | nil => exact fun _ _ h => h
  | @erase tree b tag rest calls final last _ ih =>
    intro q v seen
    rw [run]
    apply ih (Probe.Outputs.erase.mp saved)
    rw [set_effect]
    split
    · rfl
    · exact seen
  | @put tree b tag items rest checks calls tail key next final last ne checked ran more ih =>
    obtain ⟨head,others⟩ := (Probe.Outputs.cons ne).mp saved
    have hash : key = address (bucket items) := (Numbered.Trial.proposed ran).1
    intro q v seen
    rw [run]
    apply ih others
    rw [set_effect,hash]
    split
    · next hit =>
      intro raw m file parsed
      rw [hit] at parsed
      rw [(head raw m file parsed).1]
    · exact seen

theorem unique {dir tree b dirty t final last}
    (made : Probe.Saved dir tree b dirty t final last) (start : (tree.map Prod.fst).Nodup) :
    (final.map Prod.fst).Nodup := by
  induction made with
  | nil => exact start
  | erase _ ih | put _ _ _ _ ih =>
    apply ih
    rw [← change_eq]
    exact distinct start _ _

private theorem element {α β} {xs : List α} {ys : List β} {action : α → Result β}
    (ok : xs.mapM action = .ok ys) {y} (mem : y ∈ ys) : ∃ x ∈ xs, action x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ok; contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,first,h⟩ := result_step ok
    obtain ⟨rest,more,endEq⟩ := result_step h
    cases endEq
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨a,.head _,first⟩
    obtain ⟨x,hx,eq⟩ := ih more old
    exact ⟨x,.tail _ hx,eq⟩

theorem matching {f : Probe.Files} {tree inputs changes dirty q v}
    (cache : ∀ p ∈ (inputs : Batch), f p.1 = some p.2)
    (seen : Reads f q (List.lookup (slot q) tree) v)
    (built : rebuild tree inputs changes = .ok dirty) :
    ∀ p ∈ dirty, slot q = p.1 → p.2.lookup q = PathEffects.effect q v changes := by
  unfold rebuild at built
  split at built
  · contradiction
  simp only [pure_bind] at built
  obtain ⟨_,read,done⟩ := result_step built
  intro p h tag
  obtain ⟨base,inside,applyOK⟩ := element done h
  obtain ⟨entries,updated,eq⟩ := result_step applyOK
  cases eq
  obtain ⟨name,_,decode⟩ := element read inside
  obtain ⟨items,source,eq⟩ := result_step decode
  cases eq
  change slot q = name at tag
  subst name
  obtain ⟨sorted,old⟩ := loaded cache seen source
  have last := (applied sorted updated).2 q
  rw [old,(routing changes).2] at last
  exact last

theorem completed {dirty q v out}
    (change : ∀ p ∈ (dirty : Dirty), slot q = p.1 → p.2.lookup q = out)
    (outside : slot q ∉ dirty.map Prod.fst → v = out) : run q v dirty = out := by
  induction dirty generalizing v with
  | nil => exact outside (by simp)
  | cons pair tail ih =>
    obtain ⟨tag,items⟩ := pair
    rw [run]
    apply ih (fun p h => change p (.tail _ h))
    intro miss
    split
    · next same => exact change _ (.head _) same
    · next diff => exact outside (by simp [diff,miss])

def Changed (f : Probe.Files) (tree : Entries) (changes : Changes) (g : Probe.Files)
    (result : Entries) :=
  ∀ q, ∃ v, Query.get f tree q = some v ∧ Query.get g result q = some (PathEffects.effect q v changes)

theorem assembled {f g dir tree inputs changes dirty b t final last}
    (sorted : Sorted tree) (linked : Linked f tree) (grow : Extends f g)
    (cache : ∀ p ∈ (inputs : Batch), g p.1 = some p.2)
    (built : rebuild tree inputs changes = .ok dirty)
    (made : Probe.Saved dir tree b dirty t final last)
    (stored : Probe.Outputs (Probe.SavedAt g) dirty) (checked : Linked g (sortedByKey final)) :
    Changed f tree changes g (sortedByKey final) := by
  intro q
  obtain ⟨v,_,hit,stable⟩ := observe_path linked q
  have before := stable g grow
  have now := (steps (out := []) made stored).2 q v before
  have eq : run q v dirty = PathEffects.effect q v changes := by
    apply completed (matching cache before built)
    intro outside
    unfold PathEffects.effect
    cases miss : changes.reverse.lookup q with
    | none => rfl
    | some id => exact False.elim (outside (rebuilt_last miss built).1)
  refine ⟨v,hit,result checked ?_⟩
  rw [normalize (unique made (keys sorted)),← eq]
  exact now

end Tig.BuiltValues
