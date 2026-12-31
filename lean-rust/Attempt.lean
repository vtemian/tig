import Interrupted

namespace Tig.Probe

-- Failed open (other than ENOENT), or failed read or close on a file
-- which was opened. No following exchanges are allowed in the probe.
inductive Failure (dir : UInt32) : Trace → Prop where
  | file (name : Bytes) (f : Reply) : f.errno ≠ 0 → f.errno ≠ 2 →
    Failure dir [(⟨.file,dir,name⟩,f)]
  | data (name : Bytes) (f r cl : Reply) : f.errno = 0 → (r.errno ≠ 0 ∨ cl.errno ≠ 0) →
    Failure dir [(⟨.file,dir,name⟩,f),(⟨.read,f.value,[]⟩,r),(⟨.close,f.value,[]⟩,cl)]

def Attempt (dir : UInt32) (files : Files) (t : Trace) :=
  Reads dir files t ∨ ∃ before last, t = before ++ last ∧ Reads dir files before ∧ Failure dir last

def Missing (e : String) := e = "missing journal" ∨ e = "missing object"

theorem missing_reason (key : String) : Missing (missing key) := by
  unfold missing
  split <;> simp [Missing]

-- Invert a real failing probe. The successful prefix may have arbitrary
-- length. No consistency assumptions are needed about the failed buffer.
theorem failed_probe {α dir files before last result} {plan : Probe α}
    (read : Reads dir files before) (fault : Failure dir last)
    (run : Script.Runs (plan.run dir) (before ++ last) result) :
    ∃ e, result = .error e ∧ Missing e := by
  induction read generalizing plan with
  | nil =>
    cases fault with
    | file name f bad notAbsent =>
      cases plan with
      | done | fail => cases run
      | read key next =>
        simp only [Probe.run,Bind.bind,Script.thenDo,Script.call,Pure.pure,List.nil_append] at run
        cases run with
        | ask h =>
          simp [bad,notAbsent] at h
          cases h
          exact ⟨_,rfl,missing_reason key⟩
    | data name f r cl opened failed =>
      cases plan with
      | done | fail => cases run
      | read key next =>
        simp only [Probe.run,Bind.bind,Script.thenDo,Script.call,Pure.pure,List.nil_append] at run
        cases run with
        | ask h =>
          simp [opened] at h
          cases h with
          | ask h =>
            cases h with
            | ask h =>
              simp [failed] at h
              cases h
              exact ⟨_,rfl,missing_reason key⟩
  | @absent raw _ _ _ enoent _ ih =>
    cases plan with
    | done | fail => cases run
    | read key next =>
      simp only [Probe.run,Bind.bind,Script.thenDo,Script.call,Pure.pure,List.cons_append] at run
      generalize eq : utf8 raw = name at run
      cases run with
      | ask h => simp [enoent] at h; exact ih h
  | @present raw _ _ _ _ _ opened read closed _ ih =>
    cases plan with
    | done | fail => cases run
    | read key next =>
      simp only [Probe.run,Bind.bind,Script.thenDo,Script.call,Pure.pure,List.cons_append] at run
      generalize eq : utf8 raw = name at run
      cases run with
      | ask h =>
        simp [opened] at h
        cases h with
        | ask h =>
          cases h with
          | ask h =>
            simp [read,closed] at h
            exact ih h

theorem attempted {α dir files t result} {plan : Probe α}
    (names : Names files) (run : Script.Runs (plan.run dir) t result) (io : Attempt dir files t) :
    (Reads dir files t ∧ inspect files plan = result) ∨
      ∃ e before last, result = .error e ∧ Missing e ∧ t = before ++ last ∧
        Reads dir files before ∧ Failure dir last := by
  rcases io with reads | ⟨before,last,rfl,reads,fault⟩
  · exact .inl ⟨reads,reads_refine _ names run reads⟩
  · obtain ⟨e,eq,why⟩ := failed_probe reads fault run
    exact .inr ⟨e,before,last,eq,why,rfl,reads,fault⟩

theorem Missing.ordinary {e} (h : Missing e) : status e = 1 := by
  rcases h with rfl | rfl <;> decide

end Tig.Probe
