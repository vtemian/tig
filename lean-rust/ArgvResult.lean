import CliOutcome
import RootClaim

namespace Tig.Termination

variable {w v : IO.RealWorld} {exit : UInt32} {given : List Bytes}
  {t args body : Trace} {words : List String}

theorem tail_at {i acc n} (start : Startup i acc n args words)
    (seen : Script.At (arguments i acc n) w (args ++ body) (.done exit) v) :
    ∃ mid, Script.At (choose words) mid body (.done exit) v := by
  induction start generalizing w with
  | stop endArgs =>
    rw [arguments,List.cons_append] at seen
    cases seen with
    | next _ rest =>
      simp only [endArgs,BEq.rfl,if_true,List.nil_append] at rest
      exact ⟨_,rest⟩
  | arg ok decode _ ih =>
    rw [arguments,List.cons_append] at seen
    cases seen with
    | next _ rest =>
      simp [ok,decode] at rest
      exact ih rest

-- Only argument requests are visible on malformed encoding. On a
-- successful decode classify the body after dropping argv[0] once.
def ResultOf (given : List Bytes) (t : Trace) (exit : UInt32) (v : IO.RealWorld) :=
  match wordsOf [] given with
  | none => exit = 2 ∧ OnlyArgs t
  | some words => ∃ args body mid, t = args ++ body ∧ Startup 0 [] (2^32) args words.tail ∧
      Script.At (choose words.tail) mid body (.done exit) v ∧ Classified words.tail mid v body exit

theorem invocation (seen : Script.At program w t (.done exit) v) (invoked : Invoked given t exit) :
    ResultOf given t exit v := by
  unfold Invoked at invoked
  unfold ResultOf
  split at invoked
  · next bad => rw [bad]; exact invoked
  · next words ok =>
    rw [ok]
    obtain ⟨args,body,rfl,start,_⟩ := invoked
    obtain ⟨mid,ran⟩ := tail_at start seen
    exact ⟨args,body,mid,rfl,start,ran,cli_outcome ran⟩

theorem argv_outcome (fit : given.length < 2^32) (host : HostArgs given)
    (ok : main w = EStateM.Result.ok exit v) :
    ∃ t calls, Script.At program w t (.done exit) v ∧ Script.Issuances w t calls v ∧
      ResultOf given t exit v ∧ ∀ pre, pre <+: t → Executing given pre := by
  obtain ⟨_,_,seen,issued,_,invoked,cuts⟩ := RootClaim.returns fit host ok
  exact ⟨_,_,seen,issued,invocation seen invoked,cuts⟩

end Tig.Termination
