import WriterReturn
import Interrupted

namespace Tig.Tx
open Numbered

variable {c : Command} {data : Bytes} {name id path : String} {dir : UInt32} {t : Trace}

def Loading (dir : UInt32) (t : Trace) :=
  Script.Partial ((Probe.get "journal").run dir) t ∨
  ∃ left right raw rows, t = left ++ right ∧
    Script.Runs ((Probe.get "journal").run dir) left (.ok (some raw)) ∧
    readLog raw = .ok rows ∧ Probe.Walking dir right

theorem loading (part : Script.Partial (openView.run dir) t) : Loading dir t := by
  obtain ⟨suffix,result,run⟩ := part.extension
  unfold openView at run
  rcases Probe.split_any run with ⟨_,_,fail⟩ | ⟨raw,left,right,eq,get,rest⟩
  · exact .inl (fail.front ⟨_,rfl⟩)
  rcases split_front (show t <+: left ++ right from ⟨suffix,eq⟩) with early | ⟨tail,rfl,pre⟩
  · exact .inl (get.front early)
  have short (empty : right = []) : Loading dir (left ++ tail) := by
    rw [empty,List.prefix_nil] at pre
    rw [pre,List.append_nil]
    exact .inl get.partialRun
  cases raw with
  | none => cases rest; exact short rfl
  | some raw =>
    dsimp only at rest
    cases read : readLog raw with
    | error e => rw [read] at rest; cases rest; exact short rfl
    | ok rows => exact .inr ⟨left,tail,raw,rows,rfl,get,read,Probe.walking (rest.front pre)⟩

def WhileLocked (c : Command) (data : Bytes) (name id : String) (dir : UInt32) (t : Trace) :=
  (c.create = false ∧ Script.Partial (openView.run dir) t ∧ Loading dir t) ∨
  Action c data name id dir t none

theorem while_locked (w : Writing.Writer c name id)
    (part : Script.Partial (transact dir (c.plan data)) t) :
    WhileLocked c data name id dir t := by
  by_cases old : c.create = false
  · obtain ⟨suffix,answer,run⟩ := part.extension
    obtain ⟨action,before,rest,eq,plan,last⟩ := Script.bind_runs _ _ run
    rw [Existing.split c old] at plan
    rcases Probe.split_any plan with ⟨_,rfl,bad⟩ | ⟨v,replay,work,rfl,read,second⟩
    · cases last
      rw [List.append_nil] at eq
      have front := bad.front (show t <+: before from ⟨suffix,eq⟩)
      exact .inl ⟨old,front,loading front⟩
    rw [List.append_assoc] at eq
    rcases split_front (show t <+: replay ++ (work ++ rest) from ⟨suffix,eq⟩) with
      early | ⟨tail,rfl,pre⟩
    · exact .inl ⟨old,read.front early,loading (read.front early)⟩
    obtain ⟨front,a,seed,origin⟩ := opened old (WireCache.loaded read)
    have called : Call (transact dir (dispatch c data v)) tail none := by
      rw [dispatch,if_neg (by simp [old])]
      exact (Script.Runs.followed (k := finish dir) second last).front pre
    exact .inr ⟨replay,tail,_,_,_,_,rfl,origin,called,dispatched w origin called⟩
  · cases w <;> try exact False.elim (old rfl)
    exact .inr ⟨[],t,_,_,_,_,rfl,started dir,part,dispatched (data := data) .init (started dir) part⟩

-- The lock covers exactly the replies in 'under'. A close request may be
-- pending after the whole transaction. Delivery may start only after close.
def InProgress (c : Command) (name id path : String) (t : Trace) :=
  (∃ ops answer, t <+: ops ∧ Writing.Early c path ops answer ∧ NoInstall t) ∨
  (∃ data dir setup, t <+: setup ∧ Attached c path data dir setup) ∨
  (∃ data dir setup under, t = setup ++ under ∧ Attached c path data dir setup ∧
    ((Script.Partial (transact dir (c.plan data)) under ∧ WhileLocked c data name id dir under) ∨
     ∃ answer, Script.Runs (transact dir (c.plan data)) under answer ∧
       Locked c data name id dir under answer)) ∨
  ∃ ops answer tail out code, t = ops ++ tail ∧ Ran c name id path ops answer ∧
    tail <+: out ∧ Delivered answer out code

theorem cli_writing {args} (w : Writing.Writer c name id)
    (which : route args = some (path,c.words)) (part : Script.Partial (choose args) t) :
    InProgress c name id path t := by
  obtain ⟨suffix,code,run⟩ := part.extension
  obtain ⟨ops,out,answer,eq,done,sent⟩ := cli_write w which run
  have pre : t <+: ops ++ out := ⟨suffix,eq⟩
  have delivery {tail} (now : t = ops ++ tail) (more : tail <+: out) :
      InProgress c name id path t :=
    .inr (.inr (.inr ⟨ops,answer,tail,out,code,now,done,more,sent⟩))
  rcases split_front pre with early | ⟨tail,now,more⟩
  · rcases done with ⟨safe,bad⟩ | ⟨data,dir,setup,under,closed,rfl,attached,call,h⟩
    · exact .inl ⟨_,_,early,bad,safe.front early⟩
    rcases split_front early with before | ⟨after,now,post⟩
    · rcases split_front before with entry | ⟨u,now,cut⟩
      · exact .inr (.inl ⟨_,_,_,entry,attached⟩)
      have pendingCall := call.front cut
      exact .inr (.inr (.inl ⟨_,_,_,_,now,attached,.inl ⟨pendingCall,while_locked w pendingCall⟩⟩))
    rcases List.prefix_cons_iff.mp post with rfl | ⟨_,rfl,tail⟩
    · rw [List.append_nil] at now
      exact .inr (.inr (.inl ⟨_,_,_,_,now,attached,.inr ⟨_,call,h⟩⟩))
    · rw [List.prefix_nil] at tail
      rw [tail] at now
      exact delivery (tail := []) (by simpa using now) List.nil_prefix
  · exact delivery now more

end Tig.Tx
