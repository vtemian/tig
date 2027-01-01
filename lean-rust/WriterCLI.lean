import Recording
import WritersApplied
import Visible

namespace Tig.Writing
open Numbered

inductive Writer : Command → String → String → Prop where
  | init : Writer .init "main" ""
  | branch {name id} : Writer (.branch name id) name ""
  | edit {cmd name id} : Writer (.edit cmd name id) name id
  | merge {name id other g} : Writer (.merge name id other g) name id

def Source (c : Command) (dir : UInt32) (t : Trace) (v : View) :=
  if c.create then v = .blank
  else ∃ start, start <+: t ∧ Script.Runs (openView.run dir) start (.ok v)

theorem edited {dir t v name id other g b changes p}
    (h : Script.Runs ((View.edit v name id other g b changes).run dir) t (.ok p)) :
    p.prior = v ∧ p.row.name = name ∧ p.row.expected = id ∧ p.guardID = g := by
  unfold View.edit at h
  iterate 3 obtain ⟨_,_,_,_,_,h⟩ := Probe.split_run h
  obtain ⟨⟨_,_⟩,_,_,_,_,h⟩ := Probe.split_run h
  obtain ⟨_,_,_,_,_,h⟩ := Probe.split_run h
  obtain ⟨⟨_,_⟩,_,_,_,_,h⟩ := Probe.split_run h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_,row,prior,guard⟩ := Trial.prepared h
  exact ⟨prior,by rw [row],by rw [row],guard⟩

def Requested (c : Command) (name expected : String) (dir : UInt32) (t : Trace) (p : Proposal) :=
  Source c dir t p.prior ∧ p.row.name = name ∧ p.row.expected = expected ∧
  match c with
  | .branch _ id => p.row.next = id ∧ p.batch = []
  | .merge _ _ _ guard => p.guardID = guard ∧ ∀ key, guard = some key → key = p.row.next
  | _ => p.guardID = none

-- This inversion needs no consistency between file replies. A writer
-- cannot select the read-only success arm of finish.
theorem dispatched {c name expected data dir t action} (w : Writer c name expected)
    (h : Script.Runs ((c.plan data).run dir) t (.ok action)) :
    ∃ p, action = Plan.publish p ∧ Requested c name expected dir t p := by
  cases w with
  | init =>
    rw [Command.plan] at h
    obtain ⟨p,_,_,_,run,last⟩ := Probe.split_run h
    cases last
    unfold Tig.init at run
    obtain ⟨⟨_,_⟩,_,_,_,_,prep⟩ := Probe.split_run run
    obtain ⟨_,row,prior,guard⟩ := Trial.prepared prep
    exact ⟨p,rfl,prior,by rw [row],by rw [row],guard⟩
  | branch =>
    rw [Command.plan] at h
    obtain ⟨v,start,tail,rfl,read,h⟩ := Probe.split_run h
    obtain ⟨p,_,_,_,run,last⟩ := Probe.split_run h
    cases last
    obtain ⟨empty,row,prior,_⟩ := Trial.prepared run
    exact ⟨p,rfl,⟨start,⟨tail,rfl⟩,prior.symm ▸ read⟩,by rw [row],by rw [row],by rw [row],empty⟩
  | edit =>
    rw [Command.plan,EditCommand.plan] at h
    obtain ⟨v,start,tail,rfl,read,h⟩ := Probe.split_run h
    obtain ⟨p,_,_,_,run,last⟩ := Probe.split_run h
    cases last
    unfold View.patch at run
    iterate 2 obtain ⟨_,_,_,_,_,run⟩ := Probe.split_run run
    obtain ⟨⟨_,_⟩,_,_,_,_,run⟩ := Probe.split_run run
    obtain ⟨prior,fields⟩ := edited run
    exact ⟨p,rfl,⟨start,⟨tail,rfl⟩,prior.symm ▸ read⟩,fields⟩
  | merge =>
    rw [Command.plan,mergePlan] at h
    obtain ⟨v,start,tail,rfl,read,h⟩ := Probe.split_run h
    obtain ⟨p,_,_,_,run,last⟩ := Probe.split_run h
    cases last
    unfold View.mergeInto at run
    obtain ⟨_,_,_,_,_,run⟩ := Probe.split_run run
    split at run
    · cases run
    iterate 6 obtain ⟨_,_,_,_,_,run⟩ := Probe.split_run run
    obtain ⟨prior,ref,id,guard⟩ := edited run
    exact ⟨p,rfl,⟨start,⟨tail,rfl⟩,prior.symm ▸ read⟩,ref,id,guard,
      fun _ key => p.guarded (guard.trans key)⟩

def Checked (c : Command) (data : Bytes) (dir : UInt32) (before : Trace) (p : Proposal) :=
  ∀ f, Probe.Reads dir f before →
    (∀ v, Probe.inspect f openView = .ok v → ClosedLog f v.log) →
    BoundedObjects (overlay f p.batch) →
    Prepared f data p c p.prior ∧ ClosedLog f p.prior.log ∧
      Admitted f p ∧ Grant.Certified dir before f p

theorem checked {c : Command} {data dir before p}
    (run : Script.Runs ((c.plan data).run dir) before (.ok (.publish p))) :
    Checked c data dir before p := by
  intro f reads healthy limit
  obtain ⟨v,built⟩ := Command.produced (Probe.reads_refine _ (names_consistent f) run reads)
  have old : ClosedLog f v.log := by
    cases built with
    | init => simp [ClosedLog,View.log,events,View.blank]
    | branch disk _ | edit disk _ | merge disk _ => exact healthy _ (open_iff.mpr disk)
  have prior := (built.certified old limit).1.prior
  subst v
  exact ⟨built,old,Grant.planner run reads healthy limit⟩

def Returned (c : Command) (name expected : String) (data : Bytes) (dir : UInt32)
    (before rest : Trace) (answer : Result Bytes) (out : Trace) (code : UInt32) :=
  (∃ e, Script.Runs ((c.plan data).run dir) before (.error e) ∧ rest = [] ∧
    answer = .error e ∧ code = status e) ∨
  ∃ p, Script.Runs ((c.plan data).run dir) before (.ok (.publish p)) ∧
    Requested c name expected dir before p ∧ Checked c data dir before p ∧
    Script.Runs (finish dir (.ok (.publish p))) rest answer ∧ Recording.Outcome p dir rest answer ∧
    ∀ e, answer = .error e → code = 1 ∧ ∃ r, out = [(⟨.write,2,line (utf8 e)⟩,r)]

theorem returned {c name expected data dir before rest action answer out code}
    (w : Writer c name expected) (run : Script.Runs ((c.plan data).run dir) before action)
    (finishRun : Script.Runs (finish dir action) rest answer) (sent : Delivered answer out code) :
    Returned c name expected data dir before rest answer out code := by
  cases action with
  | error e =>
    cases finishRun
    exact .inl ⟨e,run,rfl,rfl,sent.error.1⟩
  | ok plan =>
    obtain ⟨p,rfl,req⟩ := dispatched w run
    have result := finish_cases finishRun
    refine .inr ⟨p,run,req,checked run,finishRun,Recording.recorded result,?_⟩
    rintro e rfl
    exact result.persisted sent

def Early (c : Command) (path : String) (ops : Trace) (answer : Result Bytes) :=
  (c.consumes = true ∧ answer = .error "input error" ∧
    ∃ r, Reply.errno r ≠ 0 ∧ ops = [(⟨.read,0,[]⟩,r)]) ∨
  ∃ data input calls e, c.Input data input ∧ ops = input ++ calls ∧ answer = .error e ∧
    Script.Runs (repository path c.create (fun _ => c.plan data)) calls (.error e) ∧
    Denied path c.create calls e

theorem cli_write {c name expected args path t code}
    (w : Writer c name expected) (which : route args = some (path,c.words))
    (run : Script.Runs (choose args) t code) :
    ∃ operations out answer, t = operations ++ out ∧ Delivered answer out code ∧
      ((NoInstall operations ∧ code = 1 ∧ Early c path operations answer) ∨
      ∃ data input dir opening lock parent before rest closed,
        c.Input data input ∧ OpenedDir path c.create dir opening ∧ Reply.errno lock = 0 ∧
        (if c.create then Script.Runs (syncParent dir) parent true else parent = []) ∧
        operations = input ++ (opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ before ++ rest ++
          [(⟨.close,dir,[]⟩,closed)]) ∧ Probe.Walk dir before ∧
        Returned c name expected data dir before rest answer out code) := by
  obtain ⟨ops,out,answer,rfl,db,sent⟩ := Command.finished which run
  refine ⟨ops,out,answer,rfl,sent,?_⟩
  cases db with
  | stdin takes bad =>
    exact .inl ⟨by simp [NoInstall],sent.error.1.trans (by decide),.inl ⟨takes,rfl,_,bad,rfl⟩⟩
  | attach input call denied =>
    exact .inl ⟨no_install_append input.safe denied.safe,sent.error.1.trans (access_exit denied.reason),
      .inr ⟨_,_,_,_,input,rfl,rfl,call,denied⟩⟩
  | locked input _ opened acquired sync read _ install _ =>
    exact .inr ⟨_,_,_,_,_,_,_,_,_,input,opened,acquired,sync,rfl,Probe.walk read,
      returned w read install sent⟩

end Tig.Writing
