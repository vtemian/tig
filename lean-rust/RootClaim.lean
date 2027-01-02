import Invocation

namespace Tig.RootClaim

-- Classify observations of main, including any finite cut before a
-- request. Keep the actual initial and terminal worlds, even for errors.
inductive Observation where
  | cut (trace : Trace) (rest : Script UInt32) (world : IO.RealWorld)
  | returned (code : UInt32) (world : IO.RealWorld)
  | failed (error : IO.Error) (world : IO.RealWorld)

def observed (w : IO.RealWorld) : Observation → Prop
  | .cut t p u => Script.At program w t p u
  | .returned code v => main w = EStateM.Result.ok code v
  | .failed e v => main w = EStateM.Result.error e v

-- Keep realizability in the contract. A legal trace in a free script
-- need not be the trace the current host will produce.
def contract (given : List Bytes) (w : IO.RealWorld) : Observation → Prop
  | .cut t p u =>
    Script.At program w t p u ∧ Executing given t ∧
    (∃ calls, Script.Issuances w t calls u) ∧
    ∀ q k, p = .ask q k → ∀ r, Argv given [(q,r)] → Executing given (t ++ [(q,r)])
  | .returned code v =>
    ∃ t calls, Script.At program w t (.done code) v ∧ Script.Issuances w t calls v ∧
      Exited t code ∧ Invoked given t code ∧
      ∀ pre, pre <+: t → Executing given pre
  | .failed e v =>
    ∃ t q k u, Script.At program w t (.ask q k) u ∧ Executing given t ∧
      (∃ calls, Script.Issuances w t calls u) ∧ Script.single q u = EStateM.Result.error e v

variable {given : List Bytes} (fit : given.length < 2^32) (host : HostArgs given)
include fit host

theorem checked (w : IO.RealWorld) : observed w = contract given w := by
  have root := root_contract fit host w
  funext obs
  apply propext
  cases obs with
  | cut t p u =>
    constructor
    · intro seen
      obtain ⟨running,calls⟩ := root.always seen
      refine ⟨seen,running,calls,?_⟩
      rintro q k rfl
      exact root.pending seen
    · exact fun h => h.1
  | returned code v =>
    constructor
    · intro ok
      obtain ⟨t,calls,seen,actual,exit,inv⟩ := root.ends.mp ok
      refine ⟨t,calls,seen,actual,exit,inv,?_⟩
      intro pre earlier
      exact argv_cut fit (fun i r mem => actual.argv host i r (earlier.subset mem))
        (seen.finished.front earlier)
    · rintro ⟨t,calls,seen,actual,exit,inv,_⟩
      exact root.ends.mpr ⟨t,calls,seen,actual,exit,inv⟩
  | failed e v =>
    constructor
    · intro bad
      obtain ⟨t,q,k,u,seen,running,err⟩ := root.error.mp bad
      exact ⟨t,q,k,u,seen,running,seen.issued,err⟩
    · rintro ⟨t,q,k,u,seen,running,_,err⟩
      exact root.error.mpr ⟨t,q,k,u,seen,running,err⟩

theorem returns {w code v} (ok : main w = EStateM.Result.ok code v) :
    ∃ t calls, Script.At program w t (.done code) v ∧ Script.Issuances w t calls v ∧
      Exited t code ∧ Invoked given t code ∧ ∀ pre, pre <+: t → Executing given pre := by
  have ret : observed w (.returned code v) := ok
  rw [checked fit host] at ret
  exact ret

-- This is about IO.Error, including bottom in the partial fixpoint
-- model. It does not classify panics raised by the runtime.
theorem error_origin {w e v} (bad : main w = EStateM.Result.error e v) :
    ∃ t q k u, Script.At program w t (.ask q k) u ∧ Executing given t ∧
      (∃ calls, Script.Issuances w t calls u) ∧ Script.single q u = EStateM.Result.error e v := by
  have ret : observed w (.failed e v) := bad
  rw [checked fit host] at ret
  exact ret

end Tig.RootClaim
