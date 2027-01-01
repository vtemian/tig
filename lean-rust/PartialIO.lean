import Calls

namespace Tig.Script
open Transfer

-- A cut before a primitive call inside one request. The last world is
-- exactly the one from which the next primitive would be invoked.
def During {α} (op : Op) (fd : UInt32) (m : Machine α) (s : α)
    (w : IO.RealWorld) (pre : Calls) (last : α) (u : IO.RealWorld) : Prop :=
  Direct op fd w pre u ∧ Between m s pre last

theorem Direct.split {op fd w pre tail v} (h : Direct op fd w (pre ++ tail) v) :
    ∃ u, Direct op fd w pre u ∧ Direct op fd u tail v := by
  induction pre generalizing w with
  | nil => exact ⟨_,.nil _,h⟩
  | cons _ pre ih =>
    cases h with
    | next ret later =>
      obtain ⟨_,first,last⟩ := ih later
      exact ⟨_,.next ret first,last⟩

-- No assumption that the first run finishes. If the same invocation
-- ever returns, it has exactly this prefix and resumes in this world.
theorem During.forced {α op fd m} {s last : α} {w pre u calls v r}
    (cut : During op fd m s w pre last u)
    (actual : Direct op fd w calls v) (run : Transfer.Runs m s calls r) :
    ∃ tail, calls = pre ++ tail ∧ Direct op fd u tail v ∧ Transfer.Runs m last tail r := by
  obtain ⟨prefixCalls,progress⟩ := cut
  induction progress generalizing w calls with
  | start =>
    cases prefixCalls
    exact ⟨_,rfl,actual,run⟩
  | more step _ ih =>
    cases prefixCalls with
    | next first rest =>
      cases run with
      | stop stop =>
        cases actual with
        | next ret _ =>
          cases first.symm.trans ret
          rw [step] at stop
          contradiction
      | more next later =>
        cases actual with
        | next ret direct =>
          cases first.symm.trans ret
          cases step.symm.trans next
          obtain ⟨tail,rfl,h,t⟩ := ih direct later rest
          exact ⟨tail,rfl,h,t⟩

theorem Direct.unique {α op fd m} {s : α} {w a b u v x y}
    (ha : Direct op fd w a u) (ra : Transfer.Runs m s a x)
    (hb : Direct op fd w b v) (rb : Transfer.Runs m s b y) :
    a = b ∧ u = v ∧ x = y := by
  induction ra generalizing w b with
  | stop step =>
    cases ha with
    | next first rest =>
      cases rest
      cases rb with
      | stop step' =>
        cases hb with
        | next second tail =>
          cases first.symm.trans second
          cases tail
          cases step.symm.trans step'
          exact ⟨rfl,rfl,rfl⟩
      | more step' _ =>
        cases hb with
        | next second _ =>
          cases first.symm.trans second
          rw [step] at step'
          contradiction
  | more step _ ih =>
    cases ha with
    | next first rest =>
      cases rb with
      | stop step' =>
        cases hb with
        | next second _ =>
          cases first.symm.trans second
          rw [step] at step'
          contradiction
      | more step' run =>
        cases hb with
        | next second tail =>
          cases first.symm.trans second
          cases step.symm.trans step'
          obtain ⟨rfl,rfl,rfl⟩ := ih rest tail run
          exact ⟨rfl,rfl,rfl⟩

theorem Issued.unique {q w a b u v x y} (ha : Issued q w a x u) (hb : Issued q w b y v) :
    a = b ∧ u = v ∧ x = y := by
  cases ha <;> cases hb <;> try contradiction
  all_goals first
    | solve | simp_all
    | exact Direct.unique (by assumption) (by assumption) (by assumption) (by assumption)

theorem Issued.read_cut {q w pre buf r rest out v}
    (h : Issued q w (pre ++ (buf,r)::rest) out v) (read : q.op = .read) :
    ∃ u acc, During .read q.fd input ByteArray.empty w pre acc u ∧
      unpack acc = bytesIn pre ∧ buf = ByteArray.empty ∧
      Direct .read q.fd u ((buf,r)::rest) v := by
  generalize eq : pre ++ (buf,r)::rest = calls at h
  cases h with
  | read _ direct run =>
    subst calls
    obtain ⟨u,first,last⟩ := direct.split
    obtain ⟨acc,p,bufEq,_⟩ := run.beforeCall
    exact ⟨u,acc,⟨first,p⟩,p.buffered,bufEq,last⟩
  | empty wrong _ | write wrong _ _ _ => rw [read] at wrong; contradiction
  | other => contradiction

theorem Issued.write_cut {q w pre buf r rest out v}
    (h : Issued q w (pre ++ (buf,r)::rest) out v) (write : q.op = .write) :
    ∃ u, During .write q.fd output ⟨0,q.raw⟩ w pre ⟨(bytesOut pre).length,buf⟩ u ∧
      bytesOut pre ++ unpack buf = q.bytes ∧ Direct .write q.fd u ((buf,r)::rest) v := by
  generalize eq : pre ++ (buf,r)::rest = calls at h
  cases h with
  | write _ _ direct run =>
    subst calls
    obtain ⟨u,first,last⟩ := direct.split
    obtain ⟨⟨count,left⟩,p,rfl,_⟩ := run.beforeCall
    obtain ⟨bytes,size⟩ := p.remaining
    simp only [Nat.zero_add] at size
    subst count
    exact ⟨u,⟨first,p⟩,bytes,last⟩
  | read wrong _ _ => rw [write] at wrong; contradiction
  | empty => simp at eq
  | other => contradiction

end Tig.Script
