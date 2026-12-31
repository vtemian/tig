import Program

namespace Tig

attribute [local instance] probeLaws

-- Once the CLI has recognized a command, malformed repository contents,
-- invalid operands and conflicts cannot turn it back into a usage error.
def Operational {α} (p : Probe α) := ∀ f, Probe.inspect f p ≠ .error "usage"

theorem Routine.operational {α} {p : Probe α} (h : Routine p) : Operational p := by
  intro f bad
  have wrong := h f _ bad
  contradiction

namespace Operational
variable {α β : Type}

theorem done {a : α} : Operational (.done a) := by intro f bad; contradiction

theorem fail {e : String} (ne : e ≠ "usage") : Operational (α := α) (.fail e) := by
  intro f bad
  exact ne (Except.error.inj bad)

theorem bind {p : Probe α} {k : α → Probe β}
    (h : Operational p) (tail : ∀ a, Operational (k a)) : Operational (p >>= k) := by
  intro f bad
  rw [Probe.inspect_bind] at bad
  cases eq : Probe.inspect f p with
  | error =>
    rw [eq] at bad
    cases bad
    exact h f eq
  | ok a =>
    rw [eq] at bad
    exact tail a f bad

theorem expect (v : View) (name id) : Operational (v.expect name id) := by
  unfold View.expect
  repeat' split
  all_goals first | exact done | exact fail (by decide)

theorem authorize (v batch row guard) : Operational (prepare v batch row guard) := by
  unfold prepare
  split
  · exact fail (by decide)
  · apply bind (Routine.snapshot _ _).operational
    intro s
    split <;> first | exact done | exact fail (by decide)

theorem edit (v : View) (name id other guard batch changes) :
    Operational (v.edit name id other guard batch changes) := by
  unfold View.edit
  apply bind (Routine.root _ _).operational
  intro root
  apply bind (Routine.fold (Routine.prefetchData _ _)).operational
  intro inputs
  apply bind (Routine.lift (Ordinary.rebuildErrors _ _ _)).operational
  intro dirty
  apply bind (Routine.fold Routine.save).operational
  rintro ⟨tree,more⟩
  apply bind (scan_ordinary _ _).operational
  intro _
  apply bind (Routine.stageBytes _ _).operational
  rintro ⟨key,all⟩
  dsimp only
  split
  · exact fail (by decide)
  · exact authorize _ _ _ _

theorem patch (v : View) (name id cmd data) :
    Operational (v.patch name id (fun _ => EditCommand.parse cmd data)) := by
  apply bind (expect _ _ _)
  intro _
  apply bind (Routine.lift (Ordinary.parse _ _)).operational
  intro edits
  apply bind (Routine.patchStage _ _).operational
  rintro ⟨_,_⟩
  exact edit _ _ _ _ _ _ _

theorem ancestor (j a b) : Operational (Probe.lift (base j a b)) := by
  unfold base
  repeat' split
  all_goals first | exact done | exact fail (by decide)

theorem changes (b x y) : Operational (Probe.lift (plan b x y)) := by
  simp only [plan]
  split
  · exact done
  · exact fail (by decide)

theorem merge (v : View) (name id other guard) :
    Operational (v.mergeInto name id other guard) := by
  unfold View.mergeInto
  apply bind (expect _ _ _)
  intro _
  split
  · exact fail (by decide)
  · apply bind (ancestor _ _ _)
    intro shared
    apply bind (Routine.entries _ _).operational
    intro b
    apply bind (Routine.entries _ _).operational
    intro x
    apply bind (Routine.entries _ _).operational
    intro y
    exact bind (changes _ _ _) fun _ => edit _ _ _ _ _ _ _

theorem command (c : Command) (data) : Operational (c.plan data) := by
  cases c with
  | init =>
    apply bind
    · apply bind (Routine.stageBytes _ _).operational
      rintro ⟨_,_⟩
      exact authorize _ _ _ _
    · exact fun _ => done
  | branch => exact bind Routine.openStore.operational fun _ => bind (authorize _ _ _ _) fun _ => done
  | edit => exact bind Routine.openStore.operational fun _ => bind (patch _ _ _ _ _) fun _ => done
  | merge => exact bind Routine.openStore.operational fun _ => bind (merge _ _ _ _ _) fun _ => done
  | _ => exact (Routine.queries _ _ trivial).operational

end Operational

theorem Step.ordinary (batch : Batch) (bytes : Bytes) (s : Step)
    (h : s ∈ Step.program batch bytes) : status s.reason = 1 := by
  simp only [program,List.mem_append,List.mem_flatMap,replace,List.mem_cons,List.not_mem_nil,
             or_false] at h
  rcases h with ((⟨_,_,h⟩ | h) | h) | h
  all_goals repeat' first | subst s; rfl | rcases h with h | h

theorem Finished.usage {dir action rest} (h : Finished dir action rest (.error "usage")) :
    action = .error "usage" ∧ rest = [] := by
  generalize eq : "usage" = e at h
  cases h with
  | refusal => exact ⟨rfl,rfl⟩
  | @failed p _ s _ _ _ _ _ steps _ _ _ =>
    have wrong := Step.ordinary p.batch p.bytes s (by rw [steps]; simp)
    rw [← eq] at wrong
    contradiction

-- A recognized command reporting usage would need a planner trace that
-- violates the file model. I/O failure alone is not a counterexample.
theorem Command.usage {c : Command} {args path t}
    (which : route args = some (path,c.words)) (run : Script.Runs (choose args) t 2) :
    NoInstall t ∧ ∃ data dir before, Script.Runs ((c.plan data).run dir) before (.error "usage") ∧
      ∀ f, Probe.Names f → ¬ Probe.Attempt dir f before := by
  obtain ⟨ops,out,answer,rfl,db,sent⟩ := finished which run
  obtain ⟨rfl,_⟩ := sent.two
  generalize eq : "usage" = e at db sent
  cases db with
  | stdin => contradiction
  | attach _ _ denied =>
    have wrong := access_exit denied.reason
    rw [← eq] at wrong
    contradiction
  | @locked data input dir opening lock parent before rest closed action _ stdin _ opened
      _ sync read ro _ done =>
    subst e
    obtain ⟨rfl,rfl⟩ := done.usage
    have parentSafe : NoInstall parent := by
      split at sync
      · exact sync_safe sync
      · rw [sync]; simp [NoInstall]
    rw [List.append_nil]
    have safe := no_install_append
      (no_install_append (no_install_append opened.safe
        (b := [(⟨Op.lock,dir,[]⟩,lock)]) (by simp [NoInstall])) parentSafe) ro.safe
    refine ⟨no_install_append (no_install_append stdin.safe
      (no_install_append safe (by simp [NoInstall]))) sent.safe,data,dir,before,read,?_⟩
    intro f names io
    rcases Probe.attempted names read io with ⟨_,bad⟩ | ⟨_,_,_,same,why,_⟩
    · exact Operational.command c data f bad
    · cases same
      have impossible := why.ordinary
      contradiction

theorem invalid_command {args path cmd t code}
    (which : route args = some (path,cmd)) (unknown : ¬∃ c : Command, c.words = cmd)
    (run : Script.Runs (choose args) t code) :
    code = 2 ∧ ∃ r, t = [(⟨.write,2,line (utf8 "usage")⟩,r)] := by
  rw [routed which,(Command.complete path cmd).resolve_left unknown] at run
  exact (sent (answer := .error "usage") run).error

end Tig
