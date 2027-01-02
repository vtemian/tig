import ArgvResult

namespace Tig.RootClaim

-- Separate the pure request order from the host, so the specification
-- does not use a successful execution of main as a premise.
inductive Residual {α} : Script α → Trace → Script α → Prop where
  | start (p) : Residual p [] p
  | ask {q k r t p} : Residual (k r) t p → Residual (.ask q k) ((q,r)::t) p

inductive Answers : IO.RealWorld → Trace → IO.RealWorld → Prop where
  | nil (w) : Answers w [] w
  | cons {q w r u t v} : Script.single q w = EStateM.Result.ok r u →
      Answers u t v → Answers w ((q,r)::t) v

variable {α : Type} {p rest : Script α} {w u v : IO.RealWorld} {t : Trace}

theorem split (here : Script.At p w t rest v) : Residual p t rest ∧ Answers w t v := by
  induction here with
  | here => exact ⟨.start _,.nil _⟩
  | next h _ ih => exact ⟨.ask ih.1,.cons h ih.2⟩

theorem join (order : Residual p t rest) (host : Answers w t v) : Script.At p w t rest v := by
  induction order generalizing w with
  | start => cases host; exact .here _ _
  | ask _ ih =>
    cases host with
    | cons ret more => exact .next ret (ih more)

theorem finish {code} (order : Script.Runs p t code) (host : Answers w t v) :
    Script.At p w t (.done code) v := by
  apply join _ host
  clear host
  induction order with
  | done => exact .start _
  | ask _ ih => exact .ask ih

def Prefix (given : List Bytes) (w : IO.RealWorld) (t : Trace) (p : Script UInt32)
    (u : IO.RealWorld) :=
  Residual program t p ∧ Answers w t u ∧ Executing given t ∧
  (∃ calls, Script.Issuances w t calls u) ∧
  ∀ q k, p = .ask q k → ∀ r, Argv given [(q,r)] → Executing given (t ++ [(q,r)])

def Ends (given : List Bytes) (w : IO.RealWorld) (code : UInt32) (v : IO.RealWorld) :=
  code.toNat < 256 ∧ ∃ t calls,
    Script.Runs program t code ∧ Answers w t v ∧ Script.Issuances w t calls v ∧
    Exited t code ∧ Invoked given t code ∧ Termination.ResultOf given t code v ∧
    ∀ pre, pre <+: t → Executing given pre

def requested (given : List Bytes) (w : IO.RealWorld) : Observation → Prop
  | .cut t p u => Prefix given w t p u
  | .returned code v => Ends given w code v
  | .failed e v => ∃ t q k u, Prefix given w t (.ask q k) u ∧
      Script.single q u = EStateM.Result.error e v

variable {given : List Bytes} (fit : given.length < 2^32) (host : HostArgs given)
include fit host

theorem at_request {s : Script UInt32} (here : Script.At program w t s u) :
    Prefix given w t s u := by
  obtain ⟨order,replies⟩ := split here
  refine ⟨order,replies,here.executing fit host,here.issued,?_⟩
  rintro q k rfl
  exact here.pending fit host

-- Includes a call that never finishes. The reverse directions recover
-- the original worlds and actual main result from the given trace.
theorem io_equal (w) : observed w = requested given w := by
  funext obs
  apply propext
  cases obs with
  | cut =>
    exact ⟨at_request fit host,fun h => join h.1 h.2.1⟩
  | returned code v =>
    constructor
    · intro ok
      obtain ⟨t,calls,seen,actual,exit,inv,cuts⟩ := returns fit host ok
      refine ⟨?_,t,calls,seen.finished,(split seen).2,actual,exit,inv,
        Termination.invocation seen inv,cuts⟩
      rcases exit.2.1 with rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨_,t,_,order,replies,_,exit,_⟩
      exact main_exit.mpr ⟨t,finish order replies,exit⟩
  | failed =>
    constructor
    · intro bad
      obtain ⟨t,q,k,u,here,error⟩ := main_error.mp bad
      exact ⟨t,q,k,u,at_request fit host here,error⟩
    · rintro ⟨t,q,k,u,pre,bad⟩
      exact main_error.mpr ⟨t,q,k,u,join pre.1 pre.2.1,bad⟩

end Tig.RootClaim
