import MergeStage

namespace Tig.Preflight
open Numbered

variable {c : Command} {args : List String} {path : String} {data : Bytes} {dir : UInt32}
  {t work replay out : Trace} {v : View} {answer : Result Bytes} {exit : UInt32}
  {a : Dictionary} {seed : a.Seeded}

def Audit (dir : UInt32) (v : View) (work : Trace) (answer : Result Bytes)
    (out : Trace) (exit : UInt32) :=
  (∀ e, answer = .error e → Scan.Damaged dir v work e ∧ BranchDecision.Rejected answer out exit e 1) ∧
  ∀ f, Continuity.Closed f (v.rows.map Prod.fst) → Probe.Available dir f work →
    answer = .ok (Existing.reply v)

theorem audit_reply (loaded : WireCache.Loaded dir replay v)
    (call : Script.Runs (transact dir (Existing.after .recover data v)) work answer)
    (sent : Delivered answer out exit) : Audit dir v work answer out exit := by
  have ran := Power.queried (plan := Scan.answer v) call
  refine ⟨?_,fun _ closed reads => WireMaps.answered_audit loaded closed reads ran⟩
  rintro e rfl
  unfold Scan.answer at ran
  rcases Probe.split_any ran with ⟨_,eq,bad⟩ | ⟨_,_,_,_,_,done⟩
  · cases eq
    have damage := Scan.failed_audit bad
    exact ⟨damage,BranchDecision.rejected sent rfl (TraceFailure.damaged damage).2⟩
  · cases done

def Checks (c : Command) (data : Bytes) (a : Dictionary) (seed : a.Seeded)
    (dir : UInt32) (v : View) (work : Trace) (answer : Result Bytes) (out : Trace) (exit : UInt32) :=
  let check := fun name id => Decision name id (v.rows.map Prod.fst) work answer out exit
  match c with
  | .recover => Audit dir v work answer out exit
  | .branch name id => BranchDecision.Stage dir v name id work answer out exit
  | .edit op name id => check name id ∧
      (PatchDecision.Passed v name id → PatchStage dir v name id op data work answer out exit)
  | .merge name id other g => check name id ∧
      (PatchDecision.Passed v name id → MergeStage a seed dir v name id other g work answer out exit)
  | _ => True

theorem checks (loaded : WireCache.Loaded dir replay v) (src : MergeDecision.Source dir replay v a seed)
    (call : Script.Runs (transact dir (Existing.after c data v)) work answer)
    (sent : Delivered answer out exit) : Checks c data a seed dir v work answer out exit := by
  cases c with
  | recover => exact audit_reply loaded call sent
  | branch name id => exact BranchDecision.stage loaded call sent
  | edit op name id => exact ⟨decision_at .edit call sent,fun ok => patch_stage ok call sent⟩
  | merge name id other g => exact ⟨decision_at .merge call sent,fun ok => merge_stage src ok call sent⟩
  | _ => trivial

def Attempt (c : Command) (data : Bytes) (dir : UInt32) (t : Trace)
    (answer : Result Bytes) (out : Trace) (exit : UInt32) :=
  (∃ e, WireCache.Unloaded dir t e ∧ BranchDecision.Rejected answer out exit e 1) ∨
  ∃ v replay work front, ∃ (a : Dictionary) (seed : a.Seeded),
    t = replay ++ work ∧ Script.Runs (openView.run dir) replay (.ok v) ∧
    Tx.Source c dir replay v front a seed ∧
    Script.Runs (transact dir (Existing.after c data v)) work answer ∧
    Checks c data a seed dir v work answer out exit

def Returned (c : Command) (path : String) (t : Trace) (answer : Result Bytes)
    (out : Trace) (exit : UInt32) :=
  (∃ r, c.consumes = true ∧ Reply.errno r ≠ 0 ∧ t = [(⟨.read,0,[]⟩,r)] ∧
    BranchDecision.Rejected answer out exit "input error" 1) ∨
  (∃ data input ops e, c.Input data input ∧ t = input ++ ops ∧ Denied path false ops e ∧
    BranchDecision.Rejected answer out exit e 1) ∨
  ∃ data dir setup ops closed, Tx.Attached c path data dir setup ∧
    t = setup ++ ops ++ [(⟨.close,dir,[]⟩,closed)] ∧ Attempt c data dir ops answer out exit

-- The close reply and output attempt belong to this execution even on
-- failure. No file-map, return-code or successful-attachment premise.
theorem returned (old : c.create = false) (db : Execution c path t answer)
    (sent : Delivered answer out exit) : Returned c path t answer out exit := by
  cases db with
  | stdin takes bad => exact .inl ⟨_,takes,bad,rfl,BranchDecision.rejected sent rfl (by decide)⟩
  | attach stdin _ bad =>
    rw [old] at bad
    exact .inr (.inl ⟨_,_,_,_,stdin,rfl,bad,BranchDecision.rejected sent rfl (access_exit bad.reason)⟩)
  | @locked data input dir opening lock parent before rest closed action answer
      stdin valid opened good sync read _ last _ =>
    let setup := input ++ opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent
    refine .inr (.inr ⟨data,dir,setup,before ++ rest,closed,
      ⟨_,_,_,_,stdin,valid,opened,good,sync,rfl⟩,by simp [setup,List.append_assoc],?_⟩)
    rw [Existing.split c old] at read
    rcases Probe.split_any read with ⟨e,rfl,failed⟩ | ⟨v,replay,work,rfl,first,second⟩
    · cases last
      rw [List.append_nil]
      have bad := WireCache.load_failure failed
      exact .inl ⟨e,bad,BranchDecision.rejected sent rfl (TraceFailure.opening bad.problem).2⟩
    · have loaded := WireCache.loaded first
      obtain ⟨front,a,seed,src⟩ := Tx.opened old loaded
      have openFacts := src.2
      rw [if_neg (by simp [old])] at openFacts
      have call := Script.Runs.followed (k := finish dir) second last
      exact .inr ⟨v,replay,work ++ rest,front,a,seed,List.append_assoc _ _ _,first,src,call,
        checks loaded openFacts.2.1 call sent⟩

theorem cli_preflight (old : c.create = false) (which : route args = some (path,c.words))
    (run : Script.Runs (choose args) t exit) :
    ∃ ops answer out, t = ops ++ out ∧ Delivered answer out exit ∧ Returned c path ops answer out exit := by
  obtain ⟨_,_,_,rfl,db,sent⟩ := Command.finished which run
  exact ⟨_,_,_,rfl,sent,returned old db sent⟩

end Tig.Preflight
