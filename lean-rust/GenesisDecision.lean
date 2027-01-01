import DecisionAt

namespace Tig.Preflight
open Numbered Publication GenesisOrder

variable {dir : UInt32} {before review rest t out : Trace} {pending : Batch} {p : Proposal}
  {answer : Result Bytes} {exit : UInt32} {s : Snapshot} {a : Dictionary}

theorem init_check (s : Snapshot) :
    code .blank row s none = 0 ∨ code .blank row s none = 1 := by
  change (if Tig.valid [] (row.attach s) then 1 else 0 : Nat) = 0 ∨
    (if Tig.valid [] (row.attach s) then 1 else 0 : Nat) = 1
  split <;> simp

def GenesisCode (a : Dictionary) (dir : UInt32) (pending : Batch) (before review : Trace)
    (s : Snapshot) (n : Nat) :=
  ∃ (b : Dictionary) (seed : b.Seeded),
    let e := ReviewFields.stamped (b.index seed) .blank row s
    let x : Trial := ⟨[],raw,address raw,before,pending⟩
    let batch := [Permit.ofTrial b x ⟨raw,3,0,[]⟩]
    a.Keeps b ∧ ReviewFields.Form dir pending review .blank row none b [] e 0 ∧
    Permit.authorize [] e 0 batch = n

theorem init_code (seed : a.Seeded) (trial : GenesisOrder.Staged dir before pending)
    (decided : Decided dir .blank pending row none review s) :
    GenesisCode a dir pending before review s (code .blank row s none) := by
  obtain ⟨b,next,grow,_,form,_,_,auth⟩ := decided.2.2 a seed
    (by simp [Dictionary.Covers,View.blank,Dictionary.symbols])
  refine ⟨b,next,grow,form,auth _ ?_⟩
  have good := Permit.allowed (m := ⟨raw,3,0,[]⟩) (next := address raw)
    (x := ⟨[],raw,address raw,before,pending⟩) next trial rfl ⟨rfl,rfl,fun _ => rfl⟩
  exact Bool.and_eq_true_iff.mpr ⟨good,rfl⟩

def Recorded (p : Proposal) (dir : UInt32) (rest : Trace) (answer : Result Bytes)
    (out : Trace) (exit : UInt32) :=
  Recording.Outcome p dir rest answer ∧
  ((answer = .ok (idLine p.row.next) ∧ Delivered (.ok (idLine p.row.next)) out exit) ∨
   ∃ e, BranchDecision.Rejected answer out exit e 1)

theorem recorded (last : Script.Runs (finish dir (.ok (.publish p))) rest answer)
    (sent : Delivered answer out exit) : Recorded p dir rest answer out exit := by
  have finished := finish_cases last
  refine ⟨Recording.recorded finished,?_⟩
  cases answer with
  | ok => cases finished; exact .inl ⟨rfl,sent⟩
  | error => exact .inr ⟨_,rfl,finished.persisted sent⟩

def InitStage (a : Dictionary) (dir : UInt32) (t : Trace) (answer : Result Bytes)
    (out : Trace) (exit : UInt32) :=
  (∃ e, Probe.Refused dir [] raw t e ∧ BranchDecision.Rejected answer out exit e 1) ∨
  ∃ pending before review rest b, t = (before ++ review) ++ rest ∧ GenesisOrder.Staged dir before pending ∧
    a.Keeps b ∧ b.Seeded ∧ (∃ key, b.lookup (utf8 (address raw)) = some key) ∧
    ((∃ e, rest = [] ∧ BranchDecision.Rejected answer out exit e 1 ∧
      (Access.Targeted b dir pending row.next review (.error e) ∨
       ∃ s, GenesisCode b dir pending before review s 0 ∧ e = "invalid publication")) ∨
     ∃ p, Approved dir .blank pending row none review p ∧
       GenesisCode b dir pending before review p.target 1 ∧
       p.bytes = Tx.bytes magic .blank row ∧ Recorded p dir rest answer out exit)

theorem init_stage (seed : a.Seeded)
    (run : Script.Runs (transact dir (Command.init.plan [])) t answer)
    (sent : Delivered answer out exit) : InitStage a dir t answer out exit := by
  obtain ⟨_,_,_,rfl,h,last⟩ := Writing.completed (writer := Tig.init) run
  rcases GenesisOrder.returned h last with ⟨e,rfl,bad,rfl⟩ | ⟨pending,before,review,rfl,trial,choice⟩
  · rw [List.append_nil]
    exact .inl ⟨_,bad,BranchDecision.rejected sent rfl (Planning.refused bad).2.2⟩
  obtain ⟨assigned,keep,_⟩ := a.interned (utf8 (address raw))
  have grown := seed.grow keep
  refine .inr ⟨pending,before,review,_,_,rfl,trial,keep,grown,⟨_,assigned⟩,?_⟩
  rcases choice with ⟨e,_,denied,rfl,rfl,_⟩ | ⟨p,rfl,yes,_⟩
  · rcases denied with ⟨no,_⟩ | ⟨_,bad⟩ | ⟨s,decided,decision⟩
    · exact False.elim ((by decide : validRef row.name ≠ false) no)
    · cases bad with
      | failed fail =>
        exact .inl ⟨_,rfl,BranchDecision.rejected sent rfl (TraceFailure.target fail).2,
          .inl (.failed fail)⟩
    · have range := init_check s
      rcases decision with ⟨wrong,_⟩ | ⟨zero,rfl⟩
      · omega
      · exact .inl ⟨_,rfl,BranchDecision.rejected sent rfl (by decide),
          .inr ⟨s,zero ▸ init_code grown trial decided,rfl⟩⟩
  · obtain ⟨_,written⟩ := Tx.record (Tx.initial grown) yes rfl (Permit.genesis h)
    have one := yes.2.2.2.2.2
    exact .inr ⟨p,yes,one ▸ init_code grown trial yes.2.2.2.2.1,
      by rw [written.1,yes.1,yes.2.2.1],recorded last sent⟩

theorem cli_init_stage {path args} (which : route args = some (path,Command.words .init))
    (run : Script.Runs (choose args) t exit) :
    ∃ ops answer out, t = ops ++ out ∧ Delivered answer out exit ∧
      ((∃ e, Denied path true ops e ∧ BranchDecision.Rejected answer out exit e 1) ∨
       ∃ dir setup under closed, Tx.Attached .init path [] dir setup ∧
         ops = setup ++ under ++ [(⟨.close,dir,[]⟩,closed)] ∧
         ∀ (a : Dictionary), a.Seeded → InitStage a dir under answer out exit) := by
  obtain ⟨ops,out,answer,rfl,result,sent⟩ := Tx.cli_write .init which run
  refine ⟨ops,answer,out,rfl,sent,?_⟩
  rcases result with ⟨_,early⟩ | ⟨data,dir,setup,under,closed,rfl,attached,call,_⟩
  · rcases early with ⟨bad,_⟩ | ⟨_,_,_,e,stdin,rfl,rfl,_,denied⟩
    · contradiction
    · have empty := stdin.2
      rw [empty,List.nil_append]
      exact .inl ⟨e,denied,BranchDecision.rejected sent rfl (TraceFailure.attached denied).2⟩
  · have ⟨_,_,_,_,stdin,_⟩ := attached
    have empty : data = [] := stdin.1
    subst data
    exact .inr ⟨dir,setup,under,closed,attached,rfl,fun _ seed => init_stage seed call sent⟩

end Tig.Preflight
