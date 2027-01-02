import EditRejection
import Preflight

namespace Tig.Preflight
open Numbered PatchDecision

variable {dir : UInt32} {v : View} {name id e : String} {op : EditCommand} {data : Bytes}
  {t out : Trace} {answer : Result Bytes} {exit : UInt32}

theorem checked (hex : hexWord 64 id = true)
    (tip : WireIndex.lastID (utf8 name) [] (MergeDecision.events v) = utf8 id) :
    Passed v name id := by
  apply passed
  rw [WireCheck.precheck]
  unfold WireCheck.check
  rw [if_pos hex]
  unfold MergeDecision.events WireFrame.written at tip
  rw [← List.map_reverse] at tip
  rw [if_pos tip]

def InvalidPatch (op : EditCommand) (data : Bytes) (e : String) :=
  op = .snapshot ∧ parsePatch data = .error e ∧
  ((Patch.Spec.Duplicate data ∧ e = "duplicate patch key") ∨
   (¬ Patch.Spec.Duplicate data ∧ e = "invalid JSON patch"))

theorem parse_error (bad : op.parse data = .error e) : InvalidPatch op data e := by
  cases op with
  | put | rm => contradiction
  | snapshot =>
    have fail : parsePatch data = .error e := bad
    refine ⟨rfl,fail,?_⟩
    rw [← Patch.Spec.duplicate_iff,fail]
    rcases patch_error fail with rfl | rfl <;> simp

def PatchStage (dir : UInt32) (v : View) (name id : String) (op : EditCommand)
    (data : Bytes) (t : Trace) (answer : Result Bytes) (out : Trace) (exit : UInt32) :=
  let parse := fun (_ : Unit) => op.parse data
  (∃ e, BranchDecision.Rejected answer out exit e 1 ∧ Probe.Walk dir t ∧
    ((InvalidPatch op data e ∧ t = []) ∨
     (∃ edits, op.parse data = .ok edits ∧ Probe.FailedBlob dir [] edits t e) ∨
     (∃ edits pending tail, Started dir v name id parse t edits pending tail ∧
       EditDecision.Rejected dir v name id "" none pending (Trial.expected edits) tail e))) ∨
  ∃ pre rest p, t = pre ++ rest ∧ Accepted dir v name id parse pre p ∧
    Recorded p dir rest answer out exit

-- Even if the diagnostic write fails, neither a malformed patch nor
-- any rejected unguarded edit can surface as a conflict at a current tip.
theorem patch_stage (current : Passed v name id)
    (call : Script.Runs (transact dir (Existing.after (.edit op name id) data v)) t answer)
    (sent : Delivered answer out exit) : PatchStage dir v name id op data t answer out exit := by
  obtain ⟨pre,result,rest,rfl,run,last⟩ := Writing.completed
    (writer := v.patch name id (fun _ => op.parse data)) call
  cases result with
  | ok p => exact .inr ⟨pre,rest,p,rfl,approved run,recorded last sent⟩
  | error e =>
    cases last
    rw [List.append_nil]
    have walk := Probe.walk run
    rcases planned run with ⟨_,eq,stopped⟩ | ⟨edits,pending,tail,start,edit⟩
    · cases eq
      rcases stopped with ⟨bad,_⟩ | ⟨_,⟨bad,empty⟩ | ⟨_,parsed,fail⟩⟩
      · rw [current.1] at bad; contradiction
      · exact .inl ⟨_,BranchDecision.rejected sent rfl (Ordinary.parse op data _ bad),walk,
          .inl ⟨parse_error bad,empty⟩⟩
      · exact .inl ⟨_,BranchDecision.rejected sent rfl (Planning.failed_blob fail).2.2,walk,
          .inr (.inl ⟨_,parsed,fail⟩)⟩
    · rcases EditDecision.decide_edit edit with ⟨_,eq,bad⟩ | ⟨_,eq,_⟩
      · cases eq
        rcases edit_rejection current (show MergeDecision.valid none from rfl) bad with normal | ⟨_,_,_,_,_,wrong,_⟩
        · exact .inl ⟨_,BranchDecision.rejected sent rfl normal,walk,
            .inr (.inr ⟨_,_,_,start,bad⟩)⟩
        · contradiction
      · contradiction

end Tig.Preflight
