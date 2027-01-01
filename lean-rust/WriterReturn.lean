import DispatchEffects
import BranchReplay

namespace Tig.Tx
open Numbered

variable {c : Command} {data : Bytes} {name id path : String} {dir : UInt32}
  {t before rest : Trace} {answer : Result Bytes}

def Action (c : Command) (data : Bytes) (name id : String) (dir : UInt32)
    (t : Trace) (answer : Answer) :=
  ∃ replay work v front a seed, t = replay ++ work ∧ Source c dir replay v front a seed ∧
    Call (transact dir (dispatch c data v)) work answer ∧
    Showing dir v front a seed name id work answer (Consequence v a seed data c)

def Locked (c : Command) (data : Bytes) (name id : String) (dir : UInt32)
    (t : Trace) (answer : Result Bytes) :=
  (∃ e, c.create = false ∧ answer = .error e ∧ Script.Runs (openView.run dir) t (.error e) ∧
    WireCache.Unloaded dir t e) ∨ Action c data name id dir t (some answer)

theorem started (dir) :
    Source .init dir [] .blank magic Dictionary.initial Dictionary.initial_seeded :=
  ⟨initial _, rfl, rfl, rfl⟩

theorem locked {action} (w : Writing.Writer c name id)
    (run : Script.Runs ((c.plan data).run dir) before action)
    (last : Script.Runs (finish dir action) rest answer) :
    Locked c data name id dir (before ++ rest) answer := by
  by_cases old : c.create = false
  · rw [Existing.split c old] at run
    rcases Probe.split_any run with ⟨e,rfl,bad⟩ | ⟨v,replay,work,rfl,read,second⟩
    · cases last
      rw [List.append_nil]
      exact .inl ⟨e,old,rfl,bad,WireCache.load_failure bad⟩
    obtain ⟨front,a,seed,origin⟩ := opened old (WireCache.loaded read)
    have called : Call (transact dir (dispatch c data v)) (work ++ rest) (some answer) := by
      rw [dispatch,if_neg (by simp [old])]
      exact Script.Runs.followed (k := finish dir) second last
    exact .inr ⟨replay,_,_,_,_,_,List.append_assoc _ _ _,origin,called,dispatched w origin called⟩
  · cases w <;> try exact False.elim (old rfl)
    have called : Call (transact dir (dispatch .init data .blank)) (before ++ rest) (some answer) :=
      Script.Runs.followed (k := finish dir) run last
    exact .inr ⟨[],_,_,_,_,_,rfl,started dir,called,dispatched .init (started dir) called⟩

def Attached (c : Command) (path : String) (data : Bytes) (dir : UInt32) (t : Trace) :=
  ∃ input opening lock parent, c.Input data input ∧ directoryPath path ∧
    OpenedDir path c.create dir opening ∧ Reply.errno lock = 0 ∧
    (if c.create then Script.Runs (syncParent dir) parent true else parent = []) ∧
    t = input ++ opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent

def Ran (c : Command) (name id path : String) (t : Trace) (answer : Result Bytes) :=
  (NoInstall t ∧ Writing.Early c path t answer) ∨
    ∃ data dir setup under closed, t = setup ++ under ++ [(⟨.close,dir,[]⟩,closed)] ∧
      Attached c path data dir setup ∧ Script.Runs (transact dir (c.plan data)) under answer ∧
      Locked c data name id dir under answer

theorem ran (w : Writing.Writer c name id) (h : Execution c path t answer) :
    Ran c name id path t answer := by
  cases h with
  | stdin takes bad => exact .inl ⟨by simp [NoInstall],.inl ⟨takes,rfl,_,bad,rfl⟩⟩
  | attach input call denied =>
    exact .inl ⟨no_install_append input.safe denied.safe,.inr ⟨_,_,_,_,input,rfl,rfl,call,denied⟩⟩
  | @locked data input dir opening lock parent before rest closed _ _ stdin valid opened acquired
      sync read _ install _ =>
    refine .inr ⟨data,dir,input ++ opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent,before ++ rest,
      closed,by simp only [List.append_assoc],⟨_,_,_,_,stdin,valid,opened,acquired,sync,rfl⟩,
      Script.Runs.followed (k := finish dir) read install,locked w read install⟩

theorem cli_write {args code} (w : Writing.Writer c name id)
    (which : route args = some (path,c.words)) (run : Script.Runs (choose args) t code) :
    ∃ ops out result, t = ops ++ out ∧ Ran c name id path ops result ∧ Delivered result out code := by
  obtain ⟨ops,out,result,rfl,db,sent⟩ := Command.finished which run
  exact ⟨ops,out,result,rfl,ran w db,sent⟩

end Tig.Tx
