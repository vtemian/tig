import Cut

namespace Tig

theorem NoInstall.front {t u} (safe : NoInstall u) (pre : t <+: u) : NoInstall t :=
  fun x mem => safe x (pre.subset mem)

theorem Command.Input.safe {c : Command} {data input} (h : c.Input data input) : NoInstall input := by
  unfold Input at h
  split at h
  · obtain ⟨_,_,_,rfl⟩ := h; simp [NoInstall]
  · rw [h.2]; simp [NoInstall]

theorem Delivered.safe {answer out code} (h : Delivered answer out code) : NoInstall out := by
  cases h <;> simp [NoInstall]

theorem Probe.ReadOnly.safe {before} (h : Probe.ReadOnly before) : NoInstall before := by
  intro item mem
  have good := h item mem
  simp at good ⊢
  grind

theorem split_front {t a b : Trace} (pre : t <+: a ++ b) :
    t <+: a ∨ ∃ u, t = a ++ u ∧ u <+: b := by
  induction a generalizing t with
  | nil => exact .inr ⟨t,rfl,pre⟩
  | cons x xs ih =>
    rcases List.prefix_cons_iff.mp pre with rfl | ⟨_,rfl,tail⟩
    · exact .inl List.nil_prefix
    · rcases ih tail with front | ⟨u,rfl,rest⟩
      · exact .inl (List.prefix_cons_iff.mpr (.inr ⟨_,rfl,front⟩))
      · exact .inr ⟨u,rfl,rest⟩

-- A cut may pass the install and include a close or a delivery. In this
-- case the installation actually finished, possibly with an error.
def AtInstall (dir : UInt32) (p : Proposal) (t : Trace) :=
  Script.Partial (p.install dir) t ∨
    ∃ rest after answer closed out code,
      t = rest ++ after ∧ Script.Runs (finish dir (.ok (.publish p))) rest answer ∧
      after <+: [(⟨Op.close,dir,[]⟩,closed)] ++ out ∧ Delivered answer out code

theorem AtInstall.steps {dir p t} (h : AtInstall dir p t) :
    ∃ rest after, t = rest ++ after ∧ Script.Partial (p.install dir) rest ∧ NoInstall after := by
  rcases h with cut | ⟨rest,after,_,_,_,_,rfl,run,pre,sent⟩
  · exact ⟨t,[],(List.append_nil _).symm,cut,by simp [NoInstall]⟩
  · exact ⟨_,_,rfl,partial_install run.partialRun,
      (no_install_append (by simp [NoInstall]) sent.safe).front pre⟩

def CommandCut (c : Command) (path : String) (t : Trace) :=
    NoInstall t ∨ ∃ data input dir opening lock parent before p during,
      c.Input data input ∧ directoryPath path ∧ OpenedDir path c.create dir opening ∧
      Reply.errno lock = 0 ∧
      (if c.create then Script.Runs (syncParent dir) parent true else parent = []) ∧
      t = input ++ opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ before ++ during ∧
      Script.Runs ((c.plan data).run dir) before (.ok (.publish p)) ∧
      Probe.ReadOnly before ∧ AtInstall dir p during

-- Applies even when the process stops before its first reply. In the
-- second case every exchange before the installation belongs to this
-- command's input, successful attachment and complete locked planner.
theorem Command.interrupted {c : Command} {args path t}
    (which : route args = some (path,c.words)) (cut : Script.Partial (choose args) t) :
    CommandCut c path t := by
  unfold CommandCut
  obtain ⟨suffix,code,run⟩ := cut.extension
  obtain ⟨ops,out,answer,eq,exec,sent⟩ := finished which run
  have pre : t <+: ops ++ out := ⟨suffix,eq⟩
  clear eq run
  cases exec with
  | stdin => exact .inl ((no_install_append (by simp [NoInstall]) sent.safe).front pre)
  | attach stdin _ denied =>
    exact .inl ((no_install_append (no_install_append stdin.safe denied.safe) sent.safe).front pre)
  | @locked data input dir opening lock parent before rest closed action answer stdin valid opened
      acquired sync read ro install _ =>
    let setup := input ++ opening ++ [(⟨Op.lock,dir,[]⟩,lock)] ++ parent ++ before
    have parentSafe : NoInstall parent := by
      split at sync
      · exact sync_safe sync
      · rw [sync]; simp [NoInstall]
    have safe : NoInstall setup := no_install_append
      (no_install_append (no_install_append (no_install_append stdin.safe opened.safe)
        (by simp [NoInstall])) parentSafe) ro.safe
    have shape : t <+: setup ++ (rest ++ ([(⟨Op.close,dir,[]⟩,closed)] ++ out)) := by
      simpa only [setup,List.append_assoc] using pre
    rcases split_front shape with early | ⟨u,rfl,mid⟩
    · exact .inl (safe.front early)
    have noSteps (empty : rest = []) : NoInstall (setup ++ u) := by
      rw [empty,List.nil_append] at mid
      exact no_install_append safe ((no_install_append (by simp [NoInstall]) sent.safe).front mid)
    rcases action with _ | (_ | p)
    · cases install; exact .inl (noSteps rfl)
    · cases install; exact .inl (noSteps rfl)
    · refine .inr ⟨_,_,_,_,_,_,_,_,u,stdin,valid,opened,acquired,sync,rfl,read,ro,?_⟩
      rcases split_front mid with inside | ⟨after,rfl,late⟩
      · exact .inl (partial_install (install.front inside))
      · exact .inr ⟨rest,after,_,_,_,_,rfl,install,late,sent⟩

end Tig
