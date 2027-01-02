import Emitted
import Invocation

namespace Tig

-- Decompose the observed IO worlds at a bind, retaining an unfinished
-- request before the continuation as a separate case.
theorem Script.At.split {α β} (p : Script α) (f : α → Script β) {w t rest v}
    (cut : At (p >>= f) w t rest v) :
    (∃ q k, At p w t (.ask q k) v ∧ rest = (.ask q k >>= f)) ∨
    ∃ a pre more u, t = pre ++ more ∧ At p w pre (.done a) u ∧ At (f a) u more rest v := by
  induction p generalizing w t with
  | done a => exact .inr ⟨a,[],_,w,rfl,.here _ _,cut⟩
  | ask q k ih =>
    change At (.ask q fun r => k r >>= f) w t rest v at cut
    cases cut with
    | here => exact .inl ⟨q,k,.here _ _,rfl⟩
    | next ret tail =>
      rcases ih _ tail with ⟨_,_,seen,eq⟩ | ⟨a,pre,more,u,rfl,seen,after⟩
      · exact .inl ⟨_,_,.next ret seen,eq⟩
      · exact .inr ⟨a,_::pre,more,u,rfl,.next ret seen,after⟩

namespace DispatchIO
variable {args cmd : List String} {c : Command} {path : String} {w t v code}

theorem executed {answer} (cmdRun : Script.Runs (dispatch path c.words) t answer) :
    Execution c path t answer := by
  rcases Command.supplied cmdRun with ⟨takes,rfl,r,bad,rfl⟩ | ⟨data,input,ops,stdin,rfl,db⟩
  · exact .stdin takes bad
  · rcases access db with ⟨_,rfl,bad⟩ | ⟨valid,dir,o,l,s,a,b,cl,x,opened,lock,sync,rfl,read,done⟩
    · exact .attach stdin db bad
    · exact .locked stdin valid opened lock sync read (Probe.readonly _ _ read) done (finish_cases done)

theorem reporting {q k} (which : route args = some (path,c.words))
    (seen : Script.At (choose args) w t (.ask q k) v) :
    (∃ next, Script.At (dispatch path c.words) w t (.ask q next) v ∧
      ∀ r, k r = (next r >>= report)) ∨
    ∃ answer, Script.At (dispatch path c.words) w t (.done answer) v ∧
      Execution c path t answer ∧ report answer = .ask q k := by
  rw [routed which] at seen
  rcases Script.At.split _ _ seen with ⟨_,_,atCmd,eq⟩ | ⟨a,_,_,_,rfl,atCmd,after⟩
  · cases eq
    exact .inl ⟨_,atCmd,fun _ => rfl⟩
  · have ran := executed atCmd.finished
    cases a <;> simp only [report,emit] at after <;> cases after with
    | here => rw [List.append_nil]; exact .inr ⟨_,atCmd,ran,rfl⟩
    | next _ tail => cases tail

def Reported (answer : Result Bytes) (w : IO.RealWorld) (t : Trace)
    (code : UInt32) (v : IO.RealWorld) :=
  match answer with
  | .ok bytes => Emitted.DeliveredAt 1 bytes 0 w t code v
  | .error msg => Emitted.DeliveredAt 2 (line (utf8 msg)) (status msg) w t code v

theorem ready (which : route args = some (path,c.words))
    (seen : Script.At (choose args) w t (.done code) v) :
    ∃ answer pre out mid, t = pre ++ out ∧
      Script.At (dispatch path c.words) w pre (.done answer) mid ∧
      Execution c path pre answer ∧ Delivered answer out code ∧ Reported answer mid out code v := by
  rw [routed which] at seen
  rcases Script.At.split _ _ seen with ⟨_,_,_,eq⟩ | ⟨a,_,_,_,rfl,atCmd,after⟩
  · contradiction
  · refine ⟨_,_,_,_,rfl,atCmd,executed atCmd.finished,sent after.finished,?_⟩
    cases a <;> exact Emitted.emitted after

-- Invalid command forms and input failure cannot be mistaken for a
-- request that dispatches a repository with an empty payload.
theorem accepted (which : route args = some (path,cmd))
    (run : Script.Runs (choose args) t code) :
    (code ≠ 0 ∧ NoInstall t) ∨ ∃ c : Command, ∃ data input ops answer out, c.words = cmd ∧
      c.Input data input ∧ t = input ++ ops ++ out ∧
      Script.Runs (repository path c.create (fun _ => c.plan data)) ops answer ∧
      Delivered answer out code := by
  by_cases known : ∃ c : Command, c.words = cmd
  · obtain ⟨c,rfl⟩ := known
    rw [routed which] at run
    obtain ⟨a,_,_,rfl,db,reported⟩ := Script.bind_runs _ _ run
    have result := sent reported
    rcases Command.supplied db with ⟨_,rfl,r,_,rfl⟩ | ⟨data,input,ops,stdin,rfl,reached⟩
    · cases result
      exact .inl ⟨by decide,by simp [NoInstall]⟩
    · exact .inr ⟨c,data,input,ops,a,_,rfl,stdin,rfl,reached,result⟩
  · obtain ⟨rfl,_,rfl⟩ := invalid_command which known run
    exact .inl ⟨by decide,by simp [NoInstall]⟩

theorem success (which : route args = some (path,c.words))
    (seen : Script.At (choose args) w t (.done 0) v) :
    ∃ data input ops bytes mid r calls, c.Input data input ∧
      Script.Runs (repository path c.create (fun _ => c.plan data)) ops (.ok bytes) ∧
      t = input ++ ops ++ [(⟨.write,1,bytes⟩,r)] ∧
      Script.At (dispatch path c.words) w (input ++ ops) (.done (.ok bytes)) mid ∧
      Script.Issued ⟨.write,1,bytes⟩ mid calls r v ∧ r.errno = 0 ∧
      ∀ prior, Transfer.bytesOut (prior ++ calls) = Transfer.bytesOut prior ++ bytes := by
  obtain ⟨a,pre,out,mid,rfl,atCmd,_,reported,details⟩ := ready which seen
  obtain ⟨bytes,_,rfl,_,_⟩ := reported.zero
  rcases Command.supplied atCmd.finished with ⟨_,bad,_⟩ | ⟨data,input,ops,stdin,rfl,db⟩
  · contradiction
  · obtain ⟨r,calls,rfl,issued,⟨ok,_,all⟩ | ⟨_,bad,_⟩⟩ := details
    · exact ⟨data,input,ops,bytes,mid,r,calls,stdin,db,rfl,atCmd,issued,ok,all⟩
    · simp at bad

end DispatchIO
end Tig
