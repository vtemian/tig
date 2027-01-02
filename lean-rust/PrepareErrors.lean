import ProbeErrors

namespace Tig

attribute [local instance] probeLaws

theorem Routine.next {α β} {f} {p : Probe α} {k : α → Probe β} (ordinary : Routine p)
    (bad : Probe.inspect f (p >>= k) = .error "conflict") :
    ∃ a, Probe.inspect f p = .ok a ∧ Probe.inspect f (k a) = .error "conflict" := by
  rw [Probe.inspect_bind] at bad
  cases h : Probe.inspect f p with
  | error e =>
    rw [h] at bad
    cases bad
    exact False.elim ((ordinary f).noConflict h)
  | ok a =>
    rw [h] at bad
    exact ⟨a,rfl,bad⟩

theorem prepare_refused {f v batch r guard}
    (bad : Probe.inspect f (prepare v batch r guard) = .error "conflict") :
    validRef r.name = true ∧
    (∃ s, Probe.inspect f (loadSnapshot batch r.next) = .ok s) ∧
    (head r.name v.log ≠ (if r.expected.isEmpty then none else some r.expected) ∨
      ∃ required, guard = some required ∧ required ≠ r.next) := by
  unfold prepare at bad
  split at bad
  · exact False.elim ((by decide : "invalid ref" ≠ "conflict") (Except.error.inj bad))
  · next valid =>
    obtain ⟨s,read,h⟩ := (Routine.snapshot _ _).next bad
    refine ⟨by simpa using valid,⟨s,read⟩,?_⟩
    split at h
    · contradiction
    · next refused =>
      rw [check,conflict] at refused
      cases guard <;> simpa [Row.attach,Option.all] using refused
    · exact False.elim ((by decide : "invalid publication" ≠ "conflict") (Except.error.inj h))

theorem init_uncontested (f) : Probe.inspect f init ≠ .error "conflict" := by
  intro bad
  obtain ⟨⟨key,batch⟩,_,prepare⟩ := (Routine.stageBytes _ _).next bad
  have wrong := (prepare_refused prepare).2.2
  simp [View.blank,View.log,events,head,show "".isEmpty = true from by decide] at wrong

theorem fork_refused {f v name id}
    (bad : Probe.inspect f (fork v name id) = .error "conflict") :
    validRef name = true ∧ (∃ s, Probe.inspect f (loadSnapshot [] id) = .ok s) ∧
      ∃ tip, head name v.log = some tip := by
  obtain ⟨valid,loaded,h⟩ := prepare_refused bad
  refine ⟨valid,loaded,Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr ?_)⟩
  simpa [show "".isEmpty = true from by decide] using h

namespace Routine

theorem patchStage (batch edits) : Routine (stagePatch batch edits) := by
  induction edits generalizing batch with
  | nil => exact done
  | cons pair tail ih =>
    rcases pair with ⟨key,_ | bytes⟩
    · rw [stagePatch]
      apply bind (ih _)
      rintro ⟨_,_⟩
      exact done
    · rw [stagePatch]
      apply bind (stageBytes _ _)
      rintro ⟨_,_⟩
      apply bind (ih _)
      rintro ⟨_,_⟩
      exact done

theorem prefetchData (tree batch inputs change) : Routine (prefetch tree batch inputs change) := by
  simp only [prefetch,pure_bind]
  split
  · split
    · exact done
    · exact bind (fetchBytes _ _) fun _ => done
  · exact done

theorem save (state part) : Routine (saveBucket state part) := by
  rcases state with ⟨tree,batch⟩
  rcases part with ⟨tag,items⟩
  simp only [saveBucket,pure_bind]
  split
  · exact done
  · apply bind (blobs _ _)
    intro _
    apply bind (stageBytes _ _)
    rintro ⟨_,_⟩
    exact done

end Routine

def scanChildren (tree : Entries) (b : Batch) : Probe PUnit :=
  forIn tree PUnit.unit fun (tag,id) _ => do
    let _ ← child b tag id
    pure PUnit.unit
    pure (.yield PUnit.unit)

theorem scan_ordinary (tree batch) : Routine (scanChildren tree batch) := by
  apply Routine.loop
  rintro ⟨tag,id⟩ _
  exact Routine.bind (Routine.bucket _ _ _) fun _ => Routine.done

def WrongCandidate (f : Probe.Files) (v : View) (expected other : String)
    (guard : Option String) (batch : Batch) (changes : Changes) :=
    ∃ required root inputs dirty tree more key all,
      guard = some required ∧ Probe.inspect f (v.root expected) = .ok root ∧
      Probe.inspect f (changes.foldlM (prefetch root.tree batch) []) = .ok inputs ∧
      rebuild root.tree inputs changes = .ok dirty ∧
      Probe.inspect f (dirty.foldlM saveBucket (root.tree,batch)) = .ok (tree,more) ∧
      Probe.inspect f (scanChildren (sortedByKey tree) more) = .ok .unit ∧
      Probe.inspect f (stage more (snapshot ⟨expected,other,sortedByKey tree⟩)) = .ok (key,all) ∧
      key = address (snapshot ⟨expected,other,sortedByKey tree⟩) ∧ required ≠ key

-- The guard is compared with the candidate staged from this exact tree.
-- In particular, the later authorization cannot cause a second conflict
-- when the original CAS and the candidate check have both succeeded.
theorem edit_refused {f v name expected other guard batch changes}
    (valid : hexWord 64 expected = true) (current : head name (View.log v) = some expected)
    (bad : Probe.inspect f (v.edit name expected other guard batch changes) = .error "conflict") :
    WrongCandidate f v expected other guard batch changes := by
  unfold View.edit at bad
  obtain ⟨root,read,h⟩ := (Routine.root _ _).next bad
  obtain ⟨inputs,fetched,h⟩ := (Routine.fold (Routine.prefetchData _ _)).next h
  obtain ⟨dirty,rebuilt,h⟩ := (Routine.lift (Ordinary.rebuildErrors _ _ _)).next h
  rw [Probe.inspect_lift] at rebuilt
  obtain ⟨⟨tree,more⟩,saved,h⟩ := (Routine.fold Routine.save).next h
  obtain ⟨⟨⟩,scanned,h⟩ := (scan_ordinary _ _).next h
  obtain ⟨⟨key,all⟩,stored,h⟩ := (Routine.stageBytes _ _).next h
  have unequal : ∃ required, guard = some required ∧ required ≠ key := by
    dsimp only at h
    split at h
    · next wrong =>
      cases guard with
      | none => contradiction
      | some id => exact ⟨id,rfl,bne_iff_ne.mp wrong⟩
    · next agrees =>
      have nonempty : expected.isEmpty = false := by
        apply Bool.eq_false_iff.mpr
        intro empty
        rw [empty_expected empty] at valid
        contradiction
      rcases (prepare_refused h).2.2 with mismatch | ⟨required,rfl,diff⟩
      · exact False.elim (mismatch (by simp [nonempty,current]))
      · exact False.elim (agrees (bne_iff_ne.mpr diff))
  obtain ⟨required,eq,diff⟩ := unequal
  refine ⟨required,root,inputs,dirty,tree,more,key,all,eq,read,fetched,rebuilt,saved,scanned,stored,?_,diff⟩
  obtain ⟨_,_,tail⟩ := Probe.sequence stored
  obtain ⟨_,_,out⟩ := Probe.sequence tail
  cases out
  rfl

end Tig
