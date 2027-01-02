import WriterCLI
import Terminal

namespace Tig.Writing
open Numbered

-- Account for the exact sequence of primitive calls implementing this
-- write. Only the failure byte equation needs the Linux count bound.
def Sent (fd : UInt32) (payload : Bytes) (out : Reply) :=
  ∀ world calls final, Script.Issued ⟨.write,fd,payload⟩ world calls out final →
    (out.errno = 0 → ∀ prior, Transfer.bytesOut (prior ++ calls) =
      Transfer.bytesOut prior ++ payload) ∧
    (out.errno ≠ 0 → Transfer.Bounded calls → Incomplete calls payload out)

theorem sent (fd payload out) : Sent fd payload out := by
  intro world calls final issued
  constructor
  · intro ok prior
    have same : Transfer.bytesOut calls = payload := by
      simpa [Request.bytes] using (issued.written rfl).2 ok
    rw [← same]
    exact List.flatMap_append
  · intro bad counts prior
    cases issued with
    | read wrong => contradiction
    | empty => contradiction
    | other _ wrong => contradiction
    | write _ _ _ run =>
      obtain ⟨pre,last,r,h,part,err,_,all⟩ := Transfer.gives_up run bad counts prior
      exact ⟨pre,last,r,h,part,err,by simpa using all⟩

theorem after_rename {dir p t sync answer out code}
    (last : Recording.FinalSync p dir t sync) (reported : answer = Recording.report p sync)
    (delivery : Delivered answer out code) :
    Recording.FinalSync p dir t sync ∧
    ((sync.errno ≠ 0 ∧ answer = .error Recording.barrier.reason ∧ code = 1 ∧
      ∃ r, out = [(⟨.write,2,line (utf8 Recording.barrier.reason)⟩,r)] ∧
        Sent 2 (line (utf8 Recording.barrier.reason)) r) ∨
     (sync.errno = 0 ∧ answer = .ok (idLine p.row.next) ∧ ∃ r,
       out = [(⟨.write,1,idLine p.row.next⟩,r)] ∧ Sent 1 (idLine p.row.next) r ∧
       ((code = 0 ∧ r.errno = 0) ∨ (code = 1 ∧ r.errno ≠ 0)))) := by
  refine ⟨last,?_⟩
  unfold Recording.report at reported
  split at reported
  · next ok =>
    subst answer
    cases delivery with
    | success _ r =>
      refine .inr ⟨eq_of_beq ok,rfl,r,rfl,sent _ _ _,?_⟩
      by_cases good : r.errno = 0
      · exact .inl ⟨by simp [good],good⟩
      · exact .inr ⟨by simp [good],good⟩
  · next bad =>
    subst answer
    obtain ⟨eq,r,rfl⟩ := delivery.error
    exact .inl ⟨by simpa using bad,rfl,eq,r,rfl,sent _ _ _⟩

def Retained (p : Proposal) (objects : Probe.Files) :=
  ∀ i d l, FileSessions Admitted ⟨installed p,installed p⟩ objects i d l →
    Recoverable d i.durable ∧ Recoverable d i.live ∧ Extends d l ∧
    ∀ survives, let j := i.crash survives
      framed (installed p) <+: journalBytes j ∧ p.event ∈ j ∧
      ∃ tip, recover j p.row.name = some (some tip) ∧ Chain j p.row.next tip

theorem both {j objects i d l}
    (later : FileSessions Admitted ⟨j,j⟩ objects i d l) :
    (Runs j i.durable ∧ Extends objects d) ∧ (Runs j i.live ∧ Extends objects l) := by
  obtain ⟨sessions,disk,live⟩ := later.projects
  obtain ⟨a,b⟩ := continuous sessions (ack := j) ⟨.stop _,.stop _⟩
  exact ⟨⟨a,disk⟩,b,live⟩

theorem retained {p : Proposal} {f dir t reply}
    (ok : Admitted f p) (old : ClosedLog f p.prior.log)
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply)) :
    Retained p (overlay f p.batch) := by
  intro i d l later
  have cert := ok.installs old
  obtain ⟨saved,live,grows⟩ := recoverable_cuts later cert cert
  refine ⟨saved,live,grows,fun survives => ?_⟩
  have sep := ok.1.fresh.separate
  let start : Image := ⟨p.prior.log,p.prior.log⟩
  have sessions : Sessions ((Step.program p.batch p.bytes).foldl (effect p) start) i := by
    rw [(acknowledged_image sep ack start).2.choose_spec.2]
    exact later.projects.1
  exact ⟨(after_receipt ack sep sessions survives).framed_prefix,
    (no_lost_receipt ack sep sessions survives).2⟩

-- All clauses refer to the same proposal, the same object rename
-- trace and the same final directory sync. Stdout can still be lost.
def Acknowledged (c : Command) (data : Bytes) (dir : UInt32) (before rest : Trace)
    (p : Proposal) :=
  ∃ visible fd sync, rest = visible ++ [(⟨.sync,dir,[]⟩,sync)] ∧ Reply.errno sync = 0 ∧
    Step.Completed dir 0 (visibleSteps p) visible fd ∧
    ∀ f, Probe.Reads dir f before →
      (∀ v, Probe.inspect f openView = .ok v → ClosedLog f v.log) →
      BoundedObjects (overlay f p.batch) →
      Admitted f p ∧ Grant.Certified dir before f p ∧
      ∃ objects tail mid, visible = objects ++ tail ∧
        Step.Completed dir 0 (objectSteps p.batch) objects mid ∧
        Renames.image f objects = overlay f p.batch ∧
        Retained p (Renames.image f objects) ∧
        ∀ i d l, FileSessions Admitted ⟨installed p,installed p⟩ (Renames.image f objects) i d l →
          ∀ survives g, Extends d g → g "journal" = some (journalBytes (i.crash survives)) →
            Observed p.prior p data c g

theorem acknowledgement {c data dir before rest p reply}
    (facts : Checked c data dir before p)
    (ack : Script.Runs (finish dir (.ok (.publish p))) rest (.ok reply)) :
    reply = idLine p.row.next ∧ Acknowledged c data dir before rest p := by
  obtain ⟨eq,sync,⟨visible,fd,done,trace⟩,ok⟩ := Recording.acknowledged ack
  refine ⟨eq,visible,fd,sync,trace,ok,done,?_⟩
  intro f reads healthy limit
  obtain ⟨built,old,admitP,cert⟩ := facts f reads healthy limit
  obtain ⟨state,objects,tail,mid,calls,files,image,_,_,observe⟩ :=
    visible_restart p.prior.log built old limit done
  rw [state] at observe
  exact ⟨admitP,cert,objects,tail,mid,calls,files,image,
    image.symm ▸ retained admitP old ack,observe⟩

theorem cli_durable {c name expected args path t}
    (w : Writer c name expected) (which : route args = some (path,c.words))
    (run : Script.Runs (choose args) t 0) :
    directoryPath path ∧ ∃ data input dir opening lock parent before rest closed p out,
      c.Input data input ∧ OpenedDir path c.create dir opening ∧ Reply.errno lock = 0 ∧
      (if c.create then Script.Runs (syncParent dir) parent true else parent = []) ∧
      t = input ++ opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ before ++ rest ++
        [(⟨.close,dir,[]⟩,closed),(⟨.write,1,idLine (Proposal.row p).next⟩,out)] ∧
      Reply.errno out = 0 ∧ Sent 1 (idLine p.row.next) out ∧
      Script.Runs ((c.plan data).run dir) before (.ok (.publish p)) ∧
      Requested c name expected dir before p ∧ Acknowledged c data dir before rest p := by
  obtain ⟨valid,data,input,dir,opening,lock,parent,before,rest,closed,_,_,out,
    stdin,opened,held,sync,trace,good,plan,finishRun⟩ := Command.completed which run
  obtain ⟨p,rfl,req⟩ := dispatched w plan
  obtain ⟨rfl,cert⟩ := acknowledgement (checked plan) finishRun
  exact ⟨valid,data,input,dir,opening,lock,parent,before,rest,closed,p,out,
    stdin,opened,held,sync,trace,good,sent _ _ _,plan,req,cert⟩

end Tig.Writing
