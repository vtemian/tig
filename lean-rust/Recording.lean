import Usage
import InFlight

namespace Tig

theorem Step.persisted {dir tmp batch bytes t e}
    (h : Script.Runs (Step.play dir tmp (Step.program batch bytes)) t (.error e)) :
    status e = 1 := by
  obtain ⟨pre,s,rest,_,_,_,_,eq,_,_,_,_,rfl⟩ := Step.interrupted h
  exact Step.ordinary batch bytes s (by rw [eq]; simp)

theorem Finished.persisted {dir p t e out code}
    (h : Finished dir (.ok (.publish p)) t (.error e))
    (sent : Delivered (.error e) out code) :
    code = 1 ∧ ∃ r, out = [(⟨.write,2,line (utf8 e)⟩,r)] := by
  obtain ⟨eq,trace⟩ := sent.error
  cases h with
  | @failed p _ s _ _ _ _ _ steps _ _ _ =>
    exact ⟨eq.trans (Step.ordinary p.batch p.bytes s (by rw [steps]; simp)),trace⟩

namespace Recording

def barrier : Step := .barrier "uncertain commit, inspect history"

def FinalSync (p : Proposal) (dir : UInt32) (t : Trace) (r : Reply) :=
  ∃ before fd, Step.Completed dir 0 (visibleSteps p) before fd ∧
    t = before ++ [(⟨.sync,dir,[]⟩,r)]

-- Inspect the exchange even when the caller never returns to finish.
def confirmed (tail : Trace) :=
  match tail with
  | [(_,r)] => r.errno == 0
  | _ => false

theorem last_sync {dir fd tail}
    (cut : Script.Partial (Step.play dir fd [barrier]) tail) :
    confirmed tail = true ↔ ∃ r, tail = [(⟨.sync,dir,[]⟩,r)] ∧ r.errno = 0 := by
  rw [Step.play] at cut
  cases cut with
  | stop => simp [confirmed]
  | @next _ _ r t done =>
    have empty : t = [] := by
      dsimp only at done
      split at done
      · rw [Step.play] at done; cases done; rfl
      · simp [barrier,Step.abort,Step.ownsTemp] at done
        cases done; rfl
    subst t
    simp [confirmed,barrier,Step.request]

theorem complete {dir p t fd}
    (h : Step.Completed dir 0 (Step.program p.batch p.bytes) t fd) :
    ∃ r, FinalSync p dir t r ∧ r.errno = 0 := by
  change Step.Completed dir 0 (visibleSteps p ++ [barrier]) t fd at h
  obtain ⟨before,_,tmp,rfl,earlier,last⟩ := Step.cut h
  cases last with
  | @cons _ _ r _ _ _ good rest =>
    cases rest
    exact ⟨r,⟨before,tmp,earlier,rfl⟩,eq_of_beq good⟩

theorem acknowledged {p dir t bytes}
    (h : Script.Runs (finish dir (.ok (.publish p))) t (.ok bytes)) :
    bytes = idLine p.row.next ∧ ∃ r, FinalSync p dir t r ∧ r.errno = 0 := by
  obtain ⟨eq,_,done⟩ := receipt_trace h
  exact ⟨eq,complete done⟩

def Stopped (p : Proposal) (dir : UInt32) (t : Trace) (e : String) :=
  ∃ pre s rest before fd r tail, visibleSteps p = pre ++ s :: rest ∧
    Step.Completed dir 0 pre before fd ∧ t = before ++ (s.request dir fd,r)::tail ∧
    s.ok r = false ∧ Script.Runs (s.abort fd) tail (.error e) ∧ e = s.reason

theorem boundary {pre s rest} {p : Proposal}
    (steps : Step.program p.batch p.bytes = pre ++ s :: rest) :
    (∃ more, visibleSteps p = pre ++ s :: more) ∨
    (pre = visibleSteps p ∧ s = barrier ∧ rest = []) := by
  change visibleSteps p ++ [barrier] = _ at steps
  rcases List.append_eq_append_iff.mp steps with ⟨mid,rfl,eq⟩ | ⟨mid,h,eq⟩
  · cases mid with
    | nil => simp_all
    | cons x xs =>
      have := congrArg List.length eq
      simp at this
  · cases mid with
    | nil =>
      rw [List.append_nil] at h
      exact .inr ⟨h.symm,(List.cons.inj eq).1,(List.cons.inj eq).2⟩
    | cons x xs =>
      have same : s = x := (List.cons.inj eq).1
      exact .inl ⟨xs,by rw [same]; exact h⟩

def report (p : Proposal) (r : Reply) : Result Bytes :=
  if r.errno == 0 then .ok (idLine p.row.next) else .error barrier.reason

def Outcome (p : Proposal) (dir : UInt32) (t : Trace) (answer : Result Bytes) :=
  (∃ e, answer = .error e ∧ Stopped p dir t e) ∨
    ∃ r, FinalSync p dir t r ∧ answer = report p r

theorem recorded {dir p t answer}
    (h : Finished dir (.ok (.publish p)) t answer) : Outcome p dir t answer := by
  cases h with
  | receipt done =>
    obtain ⟨r,last,good⟩ := complete done
    exact .inr ⟨r,last,by simp [report,good]⟩
  | @failed p pre s rest before fd r tail steps done bad abort =>
    rcases boundary (p := p) steps with ⟨more,short⟩ | ⟨rfl,rfl,rfl⟩
    · exact .inl ⟨_,rfl,pre,s,more,before,fd,r,tail,short,done,rfl,bad,abort,rfl⟩
    · simp [barrier,Step.abort,Step.ownsTemp] at abort
      cases abort
      have failed : (r.errno == 0) = false := bad
      exact .inr ⟨r,⟨before,fd,done,rfl⟩,by simp [report,failed]⟩

private theorem followed {α β} {p : Script α} {k : α → Script β} {t u x y}
    (h : Script.Runs p t x) (rest : Script.Runs (k x) u y) :
    Script.Runs (p >>= k) (t ++ u) y := by
  induction h with
  | done => exact rest
  | ask _ ih => exact .ask (ih rest)

theorem finished {dir p t result}
    (h : Script.Runs (Proposal.install p dir) t result) :
    Outcome p dir t (result.map fun _ => idLine p.row.next) := by
  have ran : Script.Runs (finish dir (.ok (.publish p))) t
      (result.map fun _ => idLine p.row.next) := by
    rw [finish]
    rw [← List.append_nil t]
    apply followed h
    cases result <;> exact .done _
  exact recorded (finish_cases ran)

end Recording
end Tig
