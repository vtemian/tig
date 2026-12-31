import InFlight

namespace Tig

theorem Runs.suffix {j k} (runs : Runs j k) : ∃ newer, k = newer ++ j := by
  induction runs with
  | stop => exact ⟨[],rfl⟩
  | step prior e g phase disk ih =>
    obtain ⟨rows,eq⟩ := ih
    unfold restart
    split
    · exact ⟨e::rows,by rw [eq]; rfl⟩
    · exact ⟨rows,eq⟩

-- A footer is replaced as the log grows. The magic, every frame and
-- every seal up through the acknowledged row are a byte-for-byte prefix.
def framed (j : Journal) := magic ++ prefixRows "" (j.reverse.map Event.row)

theorem Runs.framed_prefix {j k} (runs : Runs j k) : framed j <+: journalBytes k := by
  obtain ⟨more,rfl⟩ := runs.suffix
  unfold journalBytes encodeLog framed
  rw [List.reverse_append,List.map_append,log_extension,← List.append_assoc]
  exact List.prefix_append _ _

theorem after_receipt {p : Proposal} {dir t reply start i}
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply))
    (sep : Separate p.batch)
    (later : Sessions ((Step.program p.batch p.bytes).foldl (effect p) start) i)
    (survives : Bool) : Runs (installed p) (i.crash survives) := by
  obtain ⟨_,_,_,synced⟩ := acknowledged_image sep ack start
  rw [synced] at later
  have keeps := continuous later (ack := installed p) ⟨.stop _,.stop _⟩
  cases survives
  · exact keeps.1
  · exact keeps.2

-- No assumption about file contents changing. Restoring exactly the old
-- payload under a later ID does not make the old CAS token usable again.
theorem moved_head {p : Proposal} {g w old}
    (updateID : p.event.expected = some old) (later : Runs (installed p) (View.log w))
    (opened : Probe.inspect g openView = .ok w) : head p.row.name w.log ≠ some old := by
  let retry : Event := { p.event with expected := some old }
  have bad : check w.log retry none = .conflict :=
    reopened_noABA opened p (disk := true) updateID
      (by rw [receipt (e := p.event) p.allowed]; exact later) rfl rfl
  intro same
  have matched : head retry.name w.log = retry.expected := same
  simp [check,conflict,matched,Option.all] at bad

theorem Ready.stale_plans {f v p dir t reply start i d l g old}
    (ready : Ready f v p) (fits : ShortStrings)
    (opened : Probe.inspect f openView = .ok v)
    (healthy : ClosedLog f v.log) (updateID : p.event.expected = some old)
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply))
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) :
    (∃ bytes, g "journal" = some bytes ∧ framed (installed p) <+: bytes) ∧
    (∀ cmd input, Probe.inspect g (EditCommand.plan cmd p.row.name old input) = .error "conflict") ∧
    (∀ incoming guard, Probe.inspect g (mergePlan p.row.name old incoming guard) = .error "conflict") := by
  obtain ⟨_,_,w,read,chosen,_⟩ := ready.reopened fits (.inr opened) healthy ack later survives saved file
  have runs := after_receipt ack ready.fresh.separate later.projects.1 survives
  have moved := moved_head updateID (by rw [chosen]; exact runs) read
  have valid : hexWord 64 old = true := by
    have row := ready.row_valid healthy
    unfold Proposal.event Row.attach at updateID
    dsimp only at updateID
    split at updateID
    · contradiction
    · next nonempty =>
      cases updateID
      simpa [Row.valid,nonempty] using (Bool.and_eq_true_iff.mp row).2
  refine ⟨⟨_,file,runs.framed_prefix⟩,?_,?_⟩
  · intro cmd input
    rw [EditCommand.plan,Probe.inspect_bind,read]
    change Probe.inspect g (w.patch _ _ _ >>= _) = _
    rw [patch_stale _ _ _ _ valid moved]
    rfl
  · intro incoming guard
    rw [mergePlan,Probe.inspect_bind,read]
    change Probe.inspect g (w.mergeInto _ _ _ _ >>= _) = _
    rw [View.mergeInto,preflight_stale _ _ _ valid moved]
    rfl

-- Carry a pure conflict to the actual locked read, install trace and
-- diagnostic. Even a failed write to stderr keeps the conflict status.
theorem refused_cli {g plan dir before result tail reply out code}
    (bad : Probe.inspect g plan = .error "conflict") (names : Probe.Names g)
    (run : Script.Runs (Probe.run dir plan) before result) (reads : Probe.Reads dir g before)
    (store : Script.Runs (finish dir result) tail reply)
    (reporting : Script.Runs (report reply) out code) :
    Probe.ReadOnly before ∧ tail = [] ∧ reply = .error "conflict" ∧ code = 3 ∧
      ∃ r, out = [(⟨.write,2,line (utf8 "conflict")⟩,r)] := by
  have eq := (Probe.reads_refine _ names run reads).symm.trans bad
  subst result
  cases store
  obtain ⟨r,trace,_⟩ := delivery reporting
  exact ⟨Probe.readonly _ _ run,rfl,rfl,diagnostic reporting,r,trace⟩

end Tig
