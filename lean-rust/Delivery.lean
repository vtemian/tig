import Responses

namespace Tig

-- Report the first failing installation request, or the exact completed
-- program. The optional close on abort is part of the trace.
inductive Finished (dir : UInt32) : Result Plan → Trace → Result Bytes → Prop where
  | refusal (e) : Finished dir (.error e) [] (.error e)
  | query (bytes) : Finished dir (.ok (.answer bytes)) [] (.ok bytes)
  | receipt {p : Proposal} {t fd} : Step.Completed dir 0 (Step.program p.batch p.bytes) t fd →
    Finished dir (.ok (.publish p)) t (.ok (idLine p.row.next))
  | failed {p : Proposal} {pre s rest before fd r tail} :
    Step.program p.batch p.bytes = pre ++ s :: rest → Step.Completed dir 0 pre before fd →
    s.ok r = false → Script.Runs (s.abort fd) tail (.error s.reason) →
    Finished dir (.ok (.publish p)) (before ++ (s.request dir fd,r)::tail) (.error s.reason)

theorem finish_cases {dir action t reply}
    (h : Script.Runs (finish dir action) t reply) : Finished dir action t reply := by
  rcases action with _ | (_ | p)
  · cases h; exact .refusal _
  · cases h; exact .query _
  · obtain ⟨x,a,b,rfl,install,last⟩ := Script.bind_runs _ _ h
    cases x with
    | ok =>
      cases last
      rw [List.append_nil]
      obtain ⟨fd,done⟩ := Step.acknowledged install
      exact .receipt done
    | error e =>
      cases last
      rw [List.append_nil]
      obtain ⟨pre,s,rest,before,fd,r,tail,eq,done,rfl,bad,abort,rfl⟩ := Step.interrupted install
      exact .failed eq done bad abort

-- Retain the actual opening, lock, input, probe and finish witnesses even
-- for a failed delivery. Only the interpretation on files needs Reads.
inductive Execution (c : Command) (path : String) : Trace → Result Bytes → Prop where
  | stdin {r} : c.consumes = true → Reply.errno r ≠ 0 →
    Execution c path [(⟨.read,0,[]⟩,r)] (.error "input error")
  | attach {data input ops e} : c.Input data input →
    Script.Runs (repository path c.create (fun _ => c.plan data)) ops (.error e) →
    Denied path c.create ops e → Execution c path (input ++ ops) (.error e)
  | locked {data input dir opening lock parent before rest closed action answer} :
    c.Input data input → directoryPath path → OpenedDir path c.create dir opening → Reply.errno lock = 0 →
    (if c.create then Script.Runs (syncParent dir) parent true else parent = []) →
    Script.Runs ((c.plan data).run dir) before action → Probe.ReadOnly before →
    Script.Runs (finish dir action) rest answer → Finished dir action rest answer →
    Execution c path (input ++ (opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ before ++ rest ++
      [(⟨.close,dir,[]⟩,closed)])) answer

theorem Command.finished {c : Command} {args path t code}
    (which : route args = some (path,c.words)) (run : Script.Runs (choose args) t code) :
    ∃ before out answer, t = before ++ out ∧ Execution c path before answer ∧
      Delivered answer out code := by
  rw [routed which] at run
  obtain ⟨answer,before,out,rfl,cmd,reporting⟩ := Script.bind_runs _ _ run
  refine ⟨before,out,answer,rfl,?_,sent reporting⟩
  rcases supplied cmd with ⟨takes,rfl,r,bad,rfl⟩ | ⟨data,input,ops,stdin,rfl,db⟩
  · exact .stdin takes bad
  · rcases access db with ⟨e,rfl,bad⟩ | ⟨valid,dir,o,l,s,a,b,cl,x,opened,lock,sync,rfl,read,done⟩
    · exact .attach stdin db bad
    · exact .locked stdin valid opened lock sync read (Probe.readonly _ _ read) done (finish_cases done)

theorem Delivered.one {answer out} (h : Delivered answer out 1) :
    (∃ bytes r, answer = .ok bytes ∧ Reply.errno r ≠ 0 ∧ out = [(⟨.write,1,bytes⟩,r)]) ∨
    (∃ msg r, answer = .error msg ∧ msg ≠ "usage" ∧ msg ≠ "conflict" ∧
      out = [(⟨.write,2,line (utf8 msg)⟩,r)]) := by
  generalize eq : (1 : UInt32) = code at h
  rw [← eq]
  cases h with
  | success bytes r =>
    split at eq
    · contradiction
    · next failed => exact .inl ⟨_,_,rfl,by simpa using failed,rfl⟩
  | diagnostic msg r =>
    unfold status at eq
    split at eq
    · contradiction
    · next notUsage =>
      split at eq
      · contradiction
      · next notConflict =>
        exact .inr ⟨msg,r,rfl,by simpa using notUsage,by simpa using notConflict,rfl⟩

theorem Delivered.two {answer out} (h : Delivered answer out 2) :
    answer = .error "usage" ∧ ∃ r, out = [(⟨.write,2,line (utf8 "usage")⟩,r)] := by
  generalize eq : (2 : UInt32) = code at h
  rw [← eq]
  cases h with
  | success bytes r => split at eq <;> contradiction
  | diagnostic msg r =>
    unfold status at eq
    split at eq
    · next hit => exact ⟨by rw [eq_of_beq hit],_,by rw [eq_of_beq hit]⟩
    · split at eq <;> contradiction

end Tig
