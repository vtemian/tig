import PrepareErrors

namespace Tig

-- All command-level reasons for status 3. Preserve the actual common
-- ancestor and three manifests whenever the merge reached comparison.
inductive Cause (f : Probe.Files) (v : View) : Command → Prop where
  | occupied {name id} : validRef name = true →
    (∃ s, Probe.inspect f (loadSnapshot [] id) = .ok s) → (∃ tip, head name v.log = some tip) →
    Cause f v (.branch name id)
  | editCAS {cmd name id} : hexWord 64 id = true → head name v.log ≠ some id →
    Cause f v (.edit cmd name id)
  | mergeCAS {name id other guard} : hexWord 64 id = true → head name v.log ≠ some id →
    Cause f v (.merge name id other guard)
  | noBase {name id other guard} : hexWord 64 id = true → head name v.log = some id →
    Option.any (fun k => !hexWord 64 k) guard = false →
    ¬ (seen v.log id = true ∧ seen v.log other = true ∧
       ∃ base, ∀ k, Maximal v.log id other k ↔ k = base) →
    Cause f v (.merge name id other guard)
  | compared {name id other guard shared b x y} :
    hexWord 64 id = true → head name v.log = some id →
    Option.any (fun k => !hexWord 64 k) guard = false →
    base v.log id other = .ok shared →
    Probe.inspect f (v.entries shared) = .ok b → Probe.inspect f (v.entries id) = .ok x →
    Probe.inspect f (v.entries other) = .ok y →
    ((∃ k, x.lookup k ≠ b.lookup k ∧ y.lookup k ≠ b.lookup k ∧ x.lookup k ≠ y.lookup k) ∨
     (∃ edits, plan b x y = .ok edits ∧ WrongCandidate f v id other guard [] edits)) →
    Cause f v (.merge name id other guard)

private theorem expected_refused {f v name id} {k : Unit → Probe Proposal}
    (bad : Probe.inspect f (View.expect v name id >>= k) = .error "conflict") :
    hexWord 64 id = true ∧ (head name v.log ≠ some id ∨
      head name v.log = some id ∧ Probe.inspect f (k ()) = .error "conflict") := by
  unfold View.expect at bad
  split at bad
  · exact False.elim ((by decide : "invalid expected ID" ≠ "conflict") (Except.error.inj bad))
  · next valid =>
    refine ⟨by simpa using valid,?_⟩
    split at bad
    · next stale => exact .inl (bne_iff_ne.mp stale)
    · next matched => exact .inr ⟨by simpa using matched,bad⟩

theorem patch_cause {f v name id data cmd}
    (bad : Probe.inspect f (View.patch v name id (fun _ => EditCommand.parse cmd data)) =
      .error "conflict") : Cause f v (.edit cmd name id) := by
  obtain ⟨valid,stale | ⟨current,h⟩⟩ := expected_refused bad
  · exact .editCAS valid stale
  · obtain ⟨edits,_,h⟩ := (Routine.lift (Ordinary.parse _ _)).next h
    obtain ⟨⟨changes,batch⟩,_,h⟩ := (Routine.patchStage _ _).next h
    obtain ⟨_,_,_,_,_,_,_,_,impossible,_⟩ := edit_refused valid current h
    contradiction

private theorem lift_failure {α β} {f} {x : Result α} {k : α → Probe β}
    (bad : Probe.inspect f (Probe.lift x >>= k) = .error "conflict") :
    x = .error "conflict" ∨ ∃ a, x = .ok a ∧ Probe.inspect f (k a) = .error "conflict" := by
  cases x with
  | error => cases bad; exact .inl rfl
  | ok a => exact .inr ⟨a,rfl,bad⟩

theorem merge_cause {f v name id other guard}
    (opened : Probe.inspect f openView = .ok v)
    (bad : Probe.inspect f (v.mergeInto name id other guard) = .error "conflict") :
    Cause f v (.merge name id other guard) := by
  obtain ⟨valid,stale | ⟨current,h⟩⟩ := expected_refused bad
  · exact .mergeCAS valid stale
  · dsimp only at h
    split at h
    · exact False.elim ((by decide : "invalid required ID" ≠ "conflict") (Except.error.inj h))
    · next validGuard =>
      have well := Bool.eq_false_iff.mpr validGuard
      rcases lift_failure h with noBase | ⟨shared,ancestor,h⟩
      · exact .noBase valid current well ((base_refused opened _ _).mp noBase)
      obtain ⟨b,baseRead,h⟩ := (Routine.entries _ _).next h
      obtain ⟨x,left,h⟩ := (Routine.entries _ _).next h
      obtain ⟨y,right,h⟩ := (Routine.entries _ _).next h
      refine .compared valid current well ancestor baseRead left right ?_
      rcases lift_failure h with divergent | ⟨edits,planned,h⟩
      · exact .inl ((plan_conflict _ _ _).mp divergent)
      · exact .inr ⟨edits,planned,edit_refused valid current h⟩

private theorem publish_error {f p}
    (bad : Probe.inspect f (p >>= fun x => pure (Plan.publish x)) = .error "conflict") :
    Probe.inspect f p = .error "conflict" := by
  rw [Probe.inspect_bind] at bad
  cases h : Probe.inspect f p <;> rw [h] at bad
  · cases bad; rfl
  · contradiction

theorem Command.cause {f c data}
    (bad : Probe.inspect f (Command.plan c data) = .error "conflict") :
    ∃ v, OnDisk f v ∧ Cause f v c := by
  cases c with
  | init => exact False.elim (init_uncontested f (publish_error bad))
  | branch name id =>
    obtain ⟨v,read,h⟩ := Routine.openStore.next bad
    obtain ⟨ref,loaded,taken⟩ := fork_refused (publish_error h)
    exact ⟨v,open_iff.mp read,.occupied ref loaded taken⟩
  | edit cmd name id =>
    obtain ⟨v,read,h⟩ := Routine.openStore.next bad
    exact ⟨v,open_iff.mp read,patch_cause (publish_error h)⟩
  | merge name id other guard =>
    obtain ⟨v,read,h⟩ := Routine.openStore.next bad
    exact ⟨v,open_iff.mp read,merge_cause read (publish_error h)⟩
  | _ => exact False.elim ((Routine.queries _ _ trivial f).noConflict bad)

def ConflictTrace (c : Command) (path : String) (t : Trace) :=
    NoInstall t ∧ directoryPath path ∧
    ∃ data input dir opening lock parent before closed out,
      c.Input data input ∧ OpenedDir path c.create dir opening ∧ Reply.errno lock = 0 ∧
      (if c.create then Script.Runs (syncParent dir) parent true else parent = []) ∧
      Probe.ReadOnly before ∧ Script.Runs ((c.plan data).run dir) before (.error "conflict") ∧
      t = input ++ opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ before ++ [(⟨.close,dir,[]⟩,closed),
        (⟨.write,2,line (utf8 "conflict")⟩,out)] ∧
      ∀ f, Probe.Names f → Probe.Attempt dir f before →
        Probe.Reads dir f before ∧ c.create = false ∧ parent = [] ∧ ∃ v, OnDisk f v ∧ Cause f v c

-- File I/O failures are admissible in the premise. A genuine conflict
-- rules them out on the planner trace, even if stderr itself failed.
theorem Command.conflict_cause {c : Command} {args path t}
    (which : route args = some (path,c.words)) (run : Script.Runs (choose args) t 3) :
    ConflictTrace c path t := by
  unfold ConflictTrace
  obtain ⟨_,out,cmd,safe,rfl⟩ := routed_three which run
  rcases supplied cmd with ⟨_,bad,_⟩ | ⟨data,input,ops,stdin,rfl,db⟩
  · exact False.elim ((by decide : "conflict" ≠ "input error") (Except.error.inj bad))
  rcases access db with ⟨e,eq,bad⟩ | ⟨valid,dir,o,l,s,a,b,cl,x,opened,lock,sync,rfl,read,last⟩
  · cases eq
    have wrong := access_exit bad.reason
    contradiction
  have refused : x = .error "conflict" ∧ b = [] := by
    cases x with
    | error => cases last; exact ⟨rfl,rfl⟩
    | ok action =>
      cases action with
      | answer => cases last
      | publish => exact False.elim (post_plan last rfl)
  obtain ⟨rfl,rfl⟩ := refused
  refine ⟨no_install_append safe (by simp [NoInstall]),valid,data,input,dir,o,l,s,a,cl,out,
    stdin,opened,lock,sync,Probe.readonly _ _ read,read,by simp [List.append_assoc],?_⟩
  intro f names io
  rcases Probe.attempted names read io with ⟨stable,bad⟩ | ⟨_,_,_,same,why,_⟩
  · obtain ⟨v,disk,why⟩ := cause bad
    have existing : c.create = false := by cases why <;> rfl
    exact ⟨stable,existing,by simpa [existing] using sync,v,disk,why⟩
  · cases same
    have impossible := why.ordinary
    contradiction

end Tig
