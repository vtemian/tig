import Rejection

namespace Tig

-- Decompose at a continuation without assuming that either side returns.
theorem Script.Partial.bind_cases {α β} (p : Script α) (k : α → Script β) {t}
    (cut : Partial (p >>= k) t) :
    Partial p t ∨ ∃ a left right, t = left ++ right ∧ Runs p left a ∧ Partial (k a) right := by
  induction p generalizing t with
  | done a => exact .inr ⟨a,[],_,rfl,.done a,cut⟩
  | ask q f ih =>
    change Partial (.ask q (fun r => f r >>= k)) t at cut
    cases cut with
    | stop => exact .inl (.stop _)
    | @next _ _ r tail h =>
      rcases ih r h with front | ⟨a,l,u,rfl,first,last⟩
      · exact .inl (.next front)
      · exact .inr ⟨a,(q,r)::l,u,rfl,.ask first,last⟩

-- Purely structural extension in the free script. There is no assumption
-- that a host will supply another reply or that this run would succeed.
theorem Script.Partial.extension {α} {p : Script α} {t} (cut : Partial p t) :
    ∃ suffix result, Runs p (t ++ suffix) result := by
  induction p generalizing t with
  | done a => cases cut; exact ⟨[],a,.done _⟩
  | ask q f ih =>
    cases cut with
    | stop =>
      let r : Reply := ⟨1,0,ByteArray.empty⟩
      obtain ⟨suffix,a,h⟩ := ih r (.stop _)
      exact ⟨(q,r)::suffix,a,.ask h⟩
    | next h =>
      obtain ⟨suffix,a,rest⟩ := ih _ h
      exact ⟨suffix,a,.ask rest⟩

theorem Script.Runs.partialRun {α} {p : Script α} {t result} (run : Runs p t result) :
    Script.Partial p t := run.front ⟨[],List.append_nil _⟩

theorem Probe.partial_reads {α dir} {p : Probe α} {t} (cut : Script.Partial (p.run dir) t) :
    Probe.ReadOnly t := by
  obtain ⟨_,_,h⟩ := cut.extension
  exact fun item mem => readonly _ _ h item (List.mem_append_left _ mem)

theorem partial_install {dir p t}
    (cut : Script.Partial (finish dir (.ok (.publish p))) t) :
    Script.Partial (p.install dir) t := by
  rcases Script.Partial.bind_cases _ _ cut with first | ⟨x,a,b,rfl,run,tail⟩
  · exact first
  · cases x <;> cases tail <;> rw [List.append_nil] <;> exact run.partialRun

-- The prefix already contains every planner read if any part of the
-- installation is observable. The proposal is determined by these reads.
theorem transact_cut {dir plan t} (cut : Script.Partial (transact dir plan) t) :
    Probe.ReadOnly t ∨ ∃ p before rest,
      t = before ++ rest ∧ Probe.ReadOnly before ∧
      Script.Runs (Probe.run dir plan) before (.ok (.publish p)) ∧
      Script.Partial (p.install dir) rest := by
  rcases Script.Partial.bind_cases _ _ cut with first | ⟨action,a,b,rfl,run,tail⟩
  · exact .inl (Probe.partial_reads first)
  have read := Probe.readonly _ _ run
  rcases action with _ | (_ | p)
  · cases tail; rw [List.append_nil]; exact .inl read
  · cases tail; rw [List.append_nil]; exact .inl read
  · exact .inr ⟨p,a,b,rfl,read,run,partial_install tail⟩

theorem Prepared.cut {c : Command} {data dir before p f t}
    (read : Script.Runs ((c.plan data).run dir) before (.ok (.publish p)))
    (names : Probe.Names f) (stable : Probe.Reads dir f before)
    (cut : Script.Partial (p.install dir) t) :
    ∃ v pre rest done tail fd, Prepared f data p c v ∧
      Step.program p.batch p.bytes = pre ++ rest ∧ t = done ++ tail ∧
      Step.Completed dir 0 pre done fd ∧ Step.Stopped dir fd rest tail := by
  obtain ⟨v,built⟩ := Command.produced (Probe.reads_refine _ names read stable)
  obtain ⟨pre,rest,done,tail,fd,steps,trace,ok,stop⟩ := Step.in_flight cut
  exact ⟨v,pre,rest,done,tail,fd,built,steps,trace,ok,stop⟩

end Tig
