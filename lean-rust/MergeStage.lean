import PatchStage

namespace Tig.Preflight
open Numbered Ancestry MergeSource MergeDecision

variable {dir : UInt32} {v : View} {name id other : String} {g : Option String} {data : Bytes}
  {t out replay : Trace} {answer : Result Bytes} {exit : UInt32} {d : Dictionary} {seed : d.Seeded}

def MergeCause (d : Dictionary) (seed : d.Seeded) (dir : UInt32) (v : View)
    (id other : String) (g : Option String) (t : Trace) :=
  let es := MergeDecision.events v
  let rs := numbered (d.index seed) v
  MergeDecision.valid g ∧
   ((t = [] ∧ Unselectable d seed v id other) ∨
    (∃ q b l r x y z, Selected d es rs id other q ∧ t = x ++ (y ++ z) ∧
      Listing.Manifest dir v q x b ∧ Listing.Manifest dir v id y l ∧
      Listing.Manifest dir v other z r ∧ plan b l r = .error "conflict" ∧
      FileConflict dir q id other t b l r) ∨
    (∃ pre tail changes, t = pre ++ tail ∧ Probe.Walk dir pre ∧
      Inputs d es rs dir v id other pre changes ∧ Mismatch dir v id other g [] changes tail))

def MergeFailure (d : Dictionary) (seed : d.Seeded) (dir : UInt32) (v : View)
    (name id other : String) (g : Option String) (t : Trace) (e : String) :=
  (¬ MergeDecision.valid g ∧ t = [] ∧ e = "invalid required ID") ∨
  (MergeDecision.valid g ∧ ∃ q, Selected d (MergeDecision.events v) (numbered (d.index seed) v) id other q ∧
    Listing.FailedInputs dir v q id other t e ∧
    ∀ f, Continuity.Closed f (v.rows.map Prod.fst) → Probe.Available dir f t → False) ∨
  (∃ changes tail, Started d seed dir v name id other g t changes tail ∧
    EditDecision.Rejected dir v name id other g [] changes tail e)

def MergeStage (d : Dictionary) (seed : d.Seeded) (dir : UInt32) (v : View)
    (name id other : String) (g : Option String) (t : Trace) (answer : Result Bytes)
    (out : Trace) (exit : UInt32) :=
  (Probe.Walk dir t ∧
   ((∃ e, BranchDecision.Rejected answer out exit e 1 ∧ MergeFailure d seed dir v name id other g t e) ∨
    (BranchDecision.Rejected answer out exit "conflict" 3 ∧ MergeCause d seed dir v id other g t))) ∨
  ∃ pre rest p, t = pre ++ rest ∧ Accepted d seed dir v name id other g pre p ∧
    Recorded p dir rest answer out exit

-- Resolve the cause before interpreting the observed loads in any file
-- map. The numeric table is the one selected at repository attachment.
theorem merge_stage (old : Source dir replay v d seed) (passed : PatchDecision.Passed v name id)
    (call : Script.Runs (transact dir (Existing.after (.merge name id other g) data v)) t answer)
    (sent : Delivered answer out exit) : MergeStage d seed dir v name id other g t answer out exit := by
  obtain ⟨pre,result,rest,rfl,run,last⟩ := Writing.completed
    (writer := v.mergeInto name id other g) call
  cases result with
  | ok p => exact .inr ⟨pre,rest,p,rfl,approved old run,recorded last sent⟩
  | error e =>
    cases last
    rw [List.append_nil]
    refine .inl ⟨Probe.walk run,?_⟩
    rcases planned old run with ⟨_,eq,stopped⟩ | ⟨changes,tail,start,edit⟩
    · cases eq
      rcases stopped with ⟨bad,_⟩ | ⟨_,⟨wrong,empty,rfl⟩ | ⟨guard,before⟩⟩
      · rw [passed.1] at bad; contradiction
      · exact .inl ⟨_,BranchDecision.rejected sent rfl (by decide),.inl ⟨wrong,empty,rfl⟩⟩
      · rcases before with ⟨_,_,_,grow,left,right,none,empty,rfl⟩ | ⟨q,chosen,bad⟩
        · exact .inr ⟨BranchDecision.rejected sent rfl (by decide),guard,
            .inl ⟨empty,unselectable old passed grow left right none⟩⟩
        · rcases bad with ⟨failed,normal⟩ | ⟨b,l,r,x,y,z,rfl,base,ours,theirs,error,rfl,diff⟩
          · exact .inl ⟨_,BranchDecision.rejected sent rfl normal.2,
              .inr (.inl ⟨guard,q,chosen,failed,intact_inputs chosen failed⟩)⟩
          · exact .inr ⟨BranchDecision.rejected sent rfl (by decide),guard,
              .inr (.inl ⟨q,b,l,r,x,y,z,chosen,rfl,base,ours,theirs,error,
                stored_conflict base ours theirs diff⟩)⟩
    · rcases EditDecision.decide_edit edit with ⟨_,eq,bad⟩ | ⟨_,eq,_⟩
      · cases eq
        rcases edit_rejection passed start.2.1 bad with normal | ⟨rfl,mismatch⟩
        · exact .inl ⟨_,BranchDecision.rejected sent rfl normal,.inr (.inr ⟨_,_,start,bad⟩)⟩
        · obtain ⟨_,guard,input,same,walk,inputs⟩ := start
          exact .inr ⟨BranchDecision.rejected sent rfl (by decide),guard,
            .inr (.inr ⟨input,tail,changes,same,walk,inputs,mismatch⟩)⟩
      · contradiction

end Tig.Preflight
