import ClaimIO
import EntryIR

namespace Tig.EntryClaim
open RootClaim IRSafety

-- A claim can constrain every prefix and every returning trace.
-- Preserve the IO error case separately from aborts and resource limits.
structure Claim where
  always : Trace → Script UInt32 → IO.RealWorld → Prop
  ensures : UInt32 → Trace → IO.RealWorld → Prop
  error : IO.Error → IO.RealWorld → Prop
  mayPanic : Bool
  total : Option (Request → Prop)
  detaches : Bool
  limit : Option (Request → Prop)

-- Partial correctness has no termination assumption, no thread-return
-- obligation and no extra operation budget. The panic bit is computed.
def generated (table : Table) (w : IO.RealWorld) : Claim where
  always t p u := observed w (.cut t p u)
  ensures code t v := observed w (.returned code v) ∧ observed w (.cut t (.done code) v)
  error e v := observed w (.failed e v)
  mayPanic := !(IRSafety.check bindings 1019 table)
  total := none
  detaches := true
  limit := none

noncomputable def mainGuarantee := generated compiled

-- No panic reports are erased. The exit and invocation predicates
-- must hold of the supplied trace itself, even at nonzero status.
def tig (args : List Bytes) (w : IO.RealWorld) : Claim where
  always := Prefix args w
  ensures code t v := Ends args w code v ∧ Prefix args w t (.done code) v ∧
    Exited t code ∧ Invoked args t code ∧ Termination.ResultOf args t code v
  error e v := requested args w (.failed e v)
  mayPanic := false
  total := none
  detaches := true
  limit := none

variable {args : List Bytes} (fit : args.length < 2^32) (host : HostArgs args)

private theorem accepted (w) {table} (ok : IRSafety.check bindings 1019 table = true) :
    (generated table w).mayPanic = false := congrArg Bool.not ok

theorem no_panic_flag (w) : (mainGuarantee w).mayPanic = false :=
  accepted w certified

include fit host in
theorem exit_clause (w) : (mainGuarantee w).ensures = (tig args w).ensures := by
  funext code t v
  apply propext
  constructor
  · rintro ⟨ret,seen⟩
    have here : Script.At program w t (.done code) v := seen
    have done : observed w (.returned code v) := ret
    rw [io_equal fit host] at done
    have prefixOK := at_request fit host here
    obtain ⟨_,issued⟩ := here.issued
    have inv := argv_outcome fit (issued.argv host) here.finished
    refine ⟨done,prefixOK,?_,inv,Termination.invocation here inv⟩
    obtain ⟨invocation,conflict⟩ := entry here.finished
    exact ⟨invocation,program_codes here.finished,conflict,here.prefix.2,
      fun _ bound given => argv_outcome bound given here.finished⟩
  · rintro ⟨ends,pre,_⟩
    refine ⟨?_,RootClaim.join pre.1 pre.2.1⟩
    change observed w (.returned code v)
    rw [io_equal fit host]
    exact ends

include fit host in
theorem checked (w) : mainGuarantee w = tig args w := by
  have always : (mainGuarantee w).always = (tig args w).always := by
    funext t p u
    exact congrFun (io_equal fit host w) (.cut t p u)
  have errors : (mainGuarantee w).error = (tig args w).error := by
    funext e v
    exact congrFun (io_equal fit host w) (.failed e v)
  have same (a b : Claim) (x : a.always = b.always) (y : a.ensures = b.ensures)
      (z : a.error = b.error) (panic : a.mayPanic = b.mayPanic) (l : a.total = b.total)
      (d : a.detaches = b.detaches) (r : a.limit = b.limit) : a = b := by
    cases a; cases b; congr
  exact same _ _ always (exit_clause fit host w) errors (no_panic_flag w) rfl rfl rfl

-- Check IO and abstract control flow independently. A failing IR
-- path need not return an IO result to be observable here.
inductive Outcome where
  | cut (t : Trace) (p : Script UInt32) (u : IO.RealWorld)
  | returned (code : UInt32) (t : Trace) (v : IO.RealWorld)
  | error (e : IO.Error) (v : IO.RealWorld)
  | fault (reason : Failure)
  | exhausted

def possible (w : IO.RealWorld) : Outcome → Prop
  | .returned code t v =>
    main w = EStateM.Result.ok code v ∧ Script.At program w t (.done code) v
  | .cut t p u => Script.At program w t p u
  | .error e v => main w = EStateM.Result.error e v
  | .fault f => Fails bindings compiled f
  | .exhausted => True

def allowed (claim : Claim) : Outcome → Prop
  | .cut t p u => claim.always t p u
  | .returned code t v => claim.ensures code t v
  | .error e v => claim.error e v
  | .fault .panic => claim.mayPanic = true
  | .fault _ => False
  | .exhausted => True

theorem starts (w) : At compiled 0 [] [] ∧ possible w (.cut [] program w) :=
  ⟨.entry,Script.At.here _ _⟩

theorem sound (w o) (run : possible w o) : allowed (mainGuarantee w) o := by
  cases o with
  | cut | returned | error => exact run
  | fault reason => exact False.elim (main_safe reason run)
  | exhausted => trivial

include fit host in
theorem keeps (w o) (run : possible w o) : allowed (tig args w) o := by
  rw [← checked fit host]
  exact sound w o run

end Tig.EntryClaim
