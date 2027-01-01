import WireOpening
import WireReply
import DispatchIO

namespace Tig.Existing
open Numbered WireIndex WireReply

-- Continuation after openView. The proof below requires an existing
-- repository, so the init alternative cannot be used.
def after (c : Command) (data : Bytes) (v : View) : Probe Plan :=
  match c with
  | .init => .fail "not an existing command"
  | .head q => do return .answer (← (fun v : View => do return idLine (← v.current q)) v)
  | .log q => do return .answer (← v.history q)
  | .recover => do return .answer (← (fun v : View => do return jsonObject (← v.audit)) v)
  | .list id => do return .answer (← (fun v : View => do return jsonObject (← v.entries id)) v)
  | .cat id key => do return .answer (← v.cat id key)
  | .branch name id => do return .publish (← fork v name id)
  | .edit cmd name id => do return .publish (← v.patch name id (fun _ => cmd.parse data))
  | .merge name id other guard => do return .publish (← v.mergeInto name id other guard)

theorem split (c : Command) (old : c.create = false) (data : Bytes) :
    c.plan data = (openView >>= after c data) := by
  cases c <;> first | rfl | contradiction

-- Trace from command startup to stdout, retaining the actual journal
-- bytes, replay cache, request payload and both sides of finish.
def Success (c : Command) (path : String) (t : Trace) (dir : UInt32) (v : View)
    (data : Bytes) (work : Trace) (action : Plan) (bytes : Bytes) :=
  ∃ input opening lock replay rest closed out,
    directoryPath path ∧ c.Input data input ∧ OpenedDir path false dir opening ∧
    Reply.errno lock = 0 ∧ Script.Runs (openView.run dir) replay (.ok v) ∧
    WireCache.Loaded dir replay v ∧ Script.Runs ((after c data v).run dir) work (.ok action) ∧
    Script.Runs (finish dir (.ok action)) rest (.ok bytes) ∧
    t = input ++ opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ replay ++ work ++ rest ++
      [(⟨.close,dir,[]⟩,closed),(⟨.write,1,bytes⟩,out)] ∧
    Reply.errno out = 0 ∧ Writing.Sent 1 bytes out

variable {args : List String} {path : String} {t : Trace} {dir : UInt32} {v : View}

theorem success {c : Command} (old : c.create = false) (which : route args = some (path,c.words))
    (ok : Script.Runs (choose args) t 0) : ∃ dir v data work act bytes,
      Success c path t dir v data work act bytes := by
  obtain ⟨valid,data,input,dir,o,l,s,a,b,cl,x,bytes,out,stdin,opened,lock,sync,eq,good,run,done⟩ :=
    Command.completed which ok
  rw [old] at opened
  have empty : s = [] := by simpa [old] using sync
  subst s
  rw [split c old] at run
  obtain ⟨v,replay,work,rfl,read,tail⟩ := Probe.split_run run
  exact ⟨dir,v,data,work,x,bytes,input,o,l,replay,b,cl,out,valid,stdin,opened,lock,read,
    WireCache.loaded read,tail,done,by simp [eq,List.append_assoc],good,Writing.sent _ _ _⟩

def events (v : View) := Correspondence.sequence (v.rows.reverse.map Prod.fst)
def latest (v : View) (q : String) := lastID (utf8 q) [] (events v).reverse
def historyLine (v : View) (q : String) :=
  line (array (wire (utf8 q) (events v).reverse))

theorem replies {replay} (loaded : WireCache.Loaded dir replay v) (q) :
    tipReply v q = (if latest v q = [] then .error "unknown ref" else .ok (line (latest v q))) ∧
    logReply v q = (if latest v q = [] then .error "unknown ref" else .ok (historyLine v q)) := by
  obtain ⟨_,_,_,_,_,_,_,_,a,seed,all,_⟩ := loaded
  obtain ⟨first,second⟩ := WireReply.replies seed v all q
  have rows := Correspondence.actual seed all
  rw [← first,← second,head_from_events seed rows,log_from_events seed rows]
  unfold latest historyLine events
  split <;> exact ⟨rfl,rfl⟩

theorem head {q} (which : route args = some (path,Command.words (.head q)))
    (ok : Script.Runs (choose args) t 0) :
    ∃ dir v, latest v q ≠ [] ∧ Success (.head q) path t dir v [] []
      (.answer (line (latest v q))) (line (latest v q)) := by
  obtain ⟨d,v,data,work,act,bytes,h⟩ := success rfl which ok
  have ⟨_,_,_,_,_,_,_,_,stdin,_,_,_,loaded,run,done,_⟩ := h
  have emp : data = [] := stdin.1
  subst data
  have tip := (replies loaded q).1
  simp only [after,View.current] at run
  unfold tipReply at tip
  cases hit : Tig.head q v.log <;> rw [hit] at run tip
  · cases run
  · cases run; cases done
    dsimp only at tip
    split at tip
    · contradiction
    · next present =>
      rw [Except.ok.inj tip] at h
      exact ⟨d,v,present,h⟩

theorem log {q} (which : route args = some (path,Command.words (.log q)))
    (ok : Script.Runs (choose args) t 0) :
    ∃ dir v, latest v q ≠ [] ∧ Success (.log q) path t dir v [] []
      (.answer (historyLine v q)) (historyLine v q) := by
  obtain ⟨d,v,data,work,act,bytes,h⟩ := success rfl which ok
  have ⟨_,_,_,_,_,_,_,_,stdin,_,_,_,loaded,run,done,_⟩ := h
  have emp : data = [] := stdin.1
  subst data
  have tip := (replies loaded q).2
  simp only [after,View.history,View.current] at run
  unfold logReply at tip
  cases hit : Tig.head q v.log <;> rw [hit] at run tip
  · cases run
  · cases run; cases done
    dsimp only at tip
    split at tip
    · contradiction
    · next present =>
      rw [Except.ok.inj tip] at h
      exact ⟨d,v,present,h⟩

end Tig.Existing
