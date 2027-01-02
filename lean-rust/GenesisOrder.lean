import PublicationDecision
import StoreInput
import DispatchIO

namespace Tig
open Numbered

namespace Writing
variable {dir : UInt32} {writer : Probe Proposal} {t : Trace}

def submit (writer : Probe Proposal) : Probe Plan := do return .publish (← writer)

theorem planned {action} (run : Script.Runs ((submit writer).run dir) t action) :
    ∃ out, Script.Runs (writer.run dir) t out ∧ action = out.map Plan.publish := by
  rcases Probe.split_any run with ⟨_,rfl,fail⟩ | ⟨_,_,_,rfl,ok,last⟩
  · exact ⟨_,fail,rfl⟩
  · cases last
    rw [List.append_nil]
    exact ⟨_,ok,rfl⟩

theorem completed {answer} (run : Script.Runs (transact dir (submit writer)) t answer) :
    ∃ before out rest, t = before ++ rest ∧ Script.Runs (writer.run dir) before out ∧
      Script.Runs (finish dir (out.map Plan.publish)) rest answer := by
  obtain ⟨_,_,_,rfl,plan,done⟩ := Script.bind_runs _ _ run
  obtain ⟨_,writer,rfl⟩ := planned plan
  exact ⟨_,_,_,rfl,writer,done⟩

theorem active {w q k v} (h : Script.At (transact dir (submit writer)) w t (.ask q k) v) :
    Probe.Pointed dir writer t q ∨
    ∃ p before rest r, t = before ++ rest ∧ Script.Runs (writer.run dir) before (.ok p) ∧
      Script.Partial (p.install dir) (rest ++ [(q,r)]) := by
  rcases Script.At.split _ _ h with ⟨_,_,cut,eq⟩ | ⟨_,_,_,_,rfl,run,cut⟩
  · cases eq
    rcases (Probe.Pointed.actual cut).split with prior | ⟨p,_,_,_,_,last⟩
    · exact .inl prior
    · exact False.elim (Probe.Pointed.pure_result (r := .ok (Plan.publish p)) last)
  · obtain ⟨out,ran,rfl⟩ := planned run.finished
    cases out with
    | error => cases cut
    | ok p =>
      let r : Reply := ⟨1,0,ByteArray.empty⟩
      exact .inr ⟨p,_,_,r,rfl,ran,partial_install (cut.extend (.next (.stop _)))⟩

end Writing

namespace GenesisOrder
open Numbered.Publication

variable {dir : UInt32} {t rest : Trace} {out : Result Proposal} {q : Request}
def raw := snapshot {}
def row : Row := ⟨"main","",address raw⟩
def Staged (dir : UInt32) (t : Trace) (pending : Batch) :=
  Trial.Ran dir ⟨[],raw,address raw,t,pending⟩

theorem prepared (h : Script.Runs (Tig.init.run dir) t out) :
    (∃ e, out = .error e ∧ Probe.Refused dir [] raw t e) ∨
    ∃ pending before review, t = before ++ review ∧ Staged dir before pending ∧
      Script.Runs ((prepare .blank pending row none).run dir) review out := by
  unfold Tig.init at h
  rcases Probe.split_any h with ⟨_,rfl,bad⟩ | ⟨⟨key,b⟩,_,_,rfl,stage,review⟩
  · exact .inl ⟨_,rfl,Probe.refused bad⟩
  · have eq := (Trial.single stage).1
    subst key
    exact .inr ⟨b,_,_,rfl,stage,review⟩

theorem pending (h : Probe.Pointed dir Tig.init t q) :
    Probe.Loading dir (address raw) t q ∨
    ∃ b before review, t = before ++ review ∧ Staged dir before b ∧
      Probe.Pointed dir (prepare .blank b row none) review q := by
  unfold Tig.init at h
  rcases h.split with first | ⟨⟨key,b⟩,_,_,rfl,stage,review⟩
  · exact .inl (StoreInput.staging first).2
  · have eq := (Trial.single stage).1
    subst key
    exact .inr ⟨b,_,_,rfl,stage,review⟩

theorem recording {p : Proposal} (h : Script.Runs (Tig.init.run dir) t (.ok p))
    (cut : Script.Partial (p.install dir) rest) :
    ∃ b before review, t = before ++ review ∧ Staged dir before b ∧
      Approved dir .blank b row none review p ∧ Permit.Passed dir t p (Permit.layouts [] [] {}) ∧
      Script.Partial (p.install dir) rest := by
  rcases prepared h with ⟨_,bad,_⟩ | ⟨b,_,_,eq,stage,read⟩
  · contradiction
  · exact ⟨b,_,_,eq,stage,approved read,Permit.genesis h,cut⟩

theorem returned {answer} (h : Script.Runs (Tig.init.run dir) t out)
    (last : Script.Runs (finish dir (out.map Plan.publish)) rest answer) :
    (∃ e, answer = .error e ∧ Probe.Refused dir [] raw t e ∧ rest = []) ∨
    ∃ b before review, t = before ++ review ∧ Staged dir before b ∧
      ((∃ e, out = .error e ∧ Refused dir .blank b row none review e ∧ rest = [] ∧
        answer = .error e ∧ NoInstall (review ++ rest)) ∨
       ∃ p, out = .ok p ∧ Approved dir .blank b row none review p ∧
         Recording.Outcome p dir rest answer) := by
  rcases prepared h with ⟨e,rfl,bad⟩ | ⟨b,_,_,eq,stage,read⟩
  · cases last; exact .inl ⟨e,rfl,bad,rfl⟩
  · exact .inr ⟨b,_,_,eq,stage,Publication.returned (by decide) read last⟩

theorem order {bytes}
    (h : Script.Runs (transact dir (Command.init.plan [])) t (.ok bytes)) :
    bytes = idLine (address raw) ∧ ∃ before b review p rest sync,
      t = (before ++ review) ++ rest ∧ Staged dir before b ∧
      Approved dir .blank b row none review p ∧
      Permit.Passed dir (before ++ review) p (Permit.layouts [] [] {}) ∧
      OrderedInstall.Ordered p dir rest sync ∧ sync.errno = 0 := by
  obtain ⟨_,out,rest,rfl,run,last⟩ := Writing.completed (writer := Tig.init) h
  rcases prepared run with ⟨_,rfl,_⟩ | ⟨b,_,_,rfl,stage,read⟩
  · cases last
  · obtain ⟨p,rfl,good,body,final,ordered,ok⟩ := Publication.order read last
    exact ⟨body,_,b,_,p,rest,final,rfl,stage,good,Permit.genesis run,ordered,ok⟩

end GenesisOrder
end Tig
