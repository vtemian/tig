import Exit
import Links

namespace Tig

-- Keep the CLI flag, parsed request, planner, authorization check, installed
-- row and bytes sent to stdout in a single chain of obligations.
def guardedPlan (name expected other required : String) : Probe Plan := do
  let v ← openView
  let p ← v.mergeInto name expected other (some required)
  return .publish p

theorem dispatch_guard (path name expected other required : String) :
    dispatch path ["merge",name,expected,other,"--require",required] =
      repository path false (fun _ => guardedPlan name expected other required) := rfl

theorem bound_guard {name expected other required f answer}
    (ok : Probe.inspect f (guardedPlan name expected other required) = .ok answer) :
    ∃ p, answer = .publish p ∧ p.row.next = required ∧ Fresh f p.batch := by
  obtain ⟨v,_,more⟩ := Probe.sequence ok
  obtain ⟨p,merge,reply⟩ := Probe.sequence more
  cases reply
  obtain ⟨fresh,guard⟩ := merge_fresh merge
  exact ⟨p,rfl,(p.guarded guard).symm,fresh⟩

theorem guarded_result {name expected other required f dir t answer rest bytes}
    (names : Probe.Names f)
    (request : Script.Runs (Probe.run dir (guardedPlan name expected other required)) t (.ok answer))
    (reads : Probe.Reads dir f t)
    (accepted : Script.Runs (finish dir (.ok answer)) rest (.ok bytes)) :
    bytes = idLine required ∧ ∃ p, answer = .publish p ∧ p.row.next = required ∧
      ∃ fd, Step.Completed dir 0 (Step.program p.batch p.bytes) rest fd := by
  obtain ⟨p,rfl,key,_⟩ := bound_guard (Probe.reads_refine _ names request reads)
  obtain ⟨out,done⟩ := receipt_trace accepted
  exact ⟨by rw [out,key], p,rfl,key,done⟩

-- The merge planner adds the second parent after obtaining an unambiguous
-- base and reading all three manifests through the authenticated graph.
theorem merge_origin {v : View} {name expected incoming g f p}
    (ok : Probe.inspect f (v.mergeInto name expected incoming g) = .ok p) :
    head name v.log = some expected ∧ ∃ (shared : String) (b x y : Entries) (edits : Changes),
      (∀ id, Maximal v.log expected incoming id ↔ id = shared) ∧
      Probe.inspect f (v.entries shared) = .ok b ∧
      Probe.inspect f (v.entries expected) = .ok x ∧
      Probe.inspect f (v.entries incoming) = .ok y ∧
      plan b x y = .ok edits ∧
      (∀ k, decision b x y k = some ((edits.reverse.lookup k).getD (x.lookup k))) ∧
      Probe.inspect f (v.edit name expected incoming g [] edits) = .ok p := by
  unfold View.mergeInto at ok
  obtain ⟨_,check,rest⟩ := Probe.sequence ok
  have matched : head name v.log = some expected := by
    unfold View.expect at check
    split at check
    · contradiction
    · split at check
      · contradiction
      · next h => simpa using h
  split at rest
  · contradiction
  · obtain ⟨_,_,h⟩ := Probe.sequence rest
    obtain ⟨shared,base,h⟩ := Probe.sequence h
    obtain ⟨b,bread,h⟩ := Probe.sequence h
    obtain ⟨x,xread,h⟩ := Probe.sequence h
    obtain ⟨y,yread,h⟩ := Probe.sequence h
    obtain ⟨edits,plan,edit⟩ := Probe.sequence h
    rw [Probe.inspect_lift] at base plan
    exact ⟨matched,shared,b,x,y,edits,sole_base base,bread,xread,yread,plan,plan_effect plan,edit⟩

end Tig
