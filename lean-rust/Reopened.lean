import StaleReplay
import RecoveredCLI

namespace Tig.Power
open Numbered Continuity

variable {c : Command} {args : List String} {path : String} {t : Trace} {exit : UInt32}

abbrev QueryResult := List Row → Probe.Files → Result Bytes → Prop

-- One delivery, including a failed output write, for every interpretation
-- of the journal and object observations on this particular execution.
def Reopened (path : String) (t : Trace) (exit : UInt32) (outcome : QueryResult) :=
  ∃ ops out answer, t = ops ++ out ∧ Delivered answer out exit ∧
    ((∃ e, Denied path false ops e ∧ answer = .error e) ∨
     ∃ dir opening lock under closed, directoryPath path ∧ OpenedDir path false dir opening ∧
       Reply.errno lock = 0 ∧
       ops = opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ under ++ [(⟨.close,dir,[]⟩,closed)] ∧
       ∀ raw old disk v, Decoded raw old v → Extends old disk → Reading dir under raw disk →
         outcome (v.rows.map Prod.fst) disk answer)

def query (plan : Probe Bytes) : Probe Plan := do return .answer (← plan)

theorem queried {dir plan work result}
    (call : Script.Runs (transact dir (query plan)) work result) :
    Script.Runs (plan.run dir) work result := by
  obtain ⟨_,_,_,rfl,run,last⟩ := Script.bind_runs _ _ call
  unfold query at run
  rcases Probe.split_any run with ⟨_,rfl,failed⟩ | ⟨_,_,_,rfl,ok,done⟩
  · cases last
    simpa using failed
  · cases done; cases last
    simpa using ok

theorem query_reopen {outcome : QueryResult} (plan : View → Probe Bytes)
    (old : c.create = false) (skip : c.consumes = false)
    (matchesPlan : ∀ v, Existing.after c [] v = query (plan v))
    (which : route args = some (path,c.words)) (run : Script.Runs (choose args) t exit)
    (interpret : ∀ {dir replay v work result disk}, WireCache.Loaded dir replay v →
      Script.Runs ((plan v).run dir) work result → Closed disk (v.rows.map Prod.fst) →
      Probe.Stable dir disk work → Probe.Available dir disk work →
      outcome (v.rows.map Prod.fst) disk result) :
    Reopened path t exit outcome := by
  obtain ⟨answer,out,sent,attempt⟩ := Existing.returned old skip which run
  rcases attempt with ⟨e,pre,rfl,bad,error,_⟩ |
    ⟨dir,opening,lock,under,closed,valid,opened,held,rfl,call⟩
  · exact ⟨pre,out,answer,rfl,sent,.inl ⟨e,bad,error⟩⟩
  refine ⟨_,_,_,rfl,sent,.inr ⟨dir,opening,lock,under,closed,valid,opened,held,rfl,?_⟩⟩
  intro raw base disk v decoded grow reads
  rcases call with ⟨e,failed,_⟩ | ⟨w,replay,work,rfl,_,loaded,after⟩
  · exact False.elim (cannot_refuse (version := (raw,base)) ⟨v,decoded⟩ grow reads failed)
  rw [matchesPlan] at after
  have action := queried after
  have ⟨get,objects,_,eq,file,read,walk,_⟩ := loaded
  rw [eq,List.append_assoc] at reads
  have also := Probe.walk action
  obtain ⟨same,stable,available⟩ := reads _ _ _ rfl file (walk.join also)
  cases same
  have rows := Except.ok.inj (decoded.read.symm.trans read)
  rw [rows]
  exact interpret loaded action (rows ▸ decoded.closed.grow grow) (stable.split walk also).2
    (available.split walk also).2

def recovery : QueryResult := fun rows _ result =>
  result = .ok (WireMaps.object (WireMaps.refs (WireFrame.written rows).reverse).toList)

theorem cli_reopen (which : route args = some (path,Command.words .recover))
    (run : Script.Runs (choose args) t exit) : Reopened path t exit recovery := by
  apply query_reopen Scan.answer rfl rfl (fun _ => rfl) which run
  intro dir replay v work result disk loaded h closed _ files
  exact WireMaps.answered_audit loaded closed files h

def refReply (name : String) (history : Bool) : QueryResult := fun rows _ result =>
  let events := (WireFrame.written rows).reverse
  let tip := WireIndex.lastID (utf8 name) [] events
  result = if tip = [] then .error "unknown ref" else
    .ok (line (if history then WireReply.array (WireReply.wire (utf8 name) events) else tip))

theorem cli_head_reopen {q} (which : route args = some (path,Command.words (.head q)))
    (run : Script.Runs (choose args) t exit) : Reopened path t exit (refReply q false) := by
  apply query_reopen (fun v => do return idLine (← v.current q)) rfl rfl (fun _ => rfl) which run
  intro dir replay v work result disk loaded h _ _ _
  have reply := (Existing.replies loaded q).1
  simp only [View.current] at h
  unfold tipReply at reply
  simp only [refReply,WireFrame.written,← List.map_reverse,Bool.false_eq_true,if_false]
  cases hit : head q v.log <;> rw [hit] at h reply <;> cases h <;> exact reply

theorem cli_log_reopen {q} (which : route args = some (path,Command.words (.log q)))
    (run : Script.Runs (choose args) t exit) : Reopened path t exit (refReply q true) := by
  apply query_reopen (fun v => v.history q) rfl rfl (fun _ => rfl) which run
  intro dir replay v work result disk loaded h _ _ _
  have reply := (Existing.replies loaded q).2
  simp only [View.history,View.current] at h
  unfold logReply at reply
  simp only [refReply,WireFrame.written,← List.map_reverse,if_true]
  cases hit : head q v.log <;> rw [hit] at h reply <;> cases h <;> exact reply

end Tig.Power
