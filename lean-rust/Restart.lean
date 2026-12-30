import Publication

namespace Tig

-- Recover the actual bytes of a projected journal, including branch rows
-- whose expected ID is encoded as the empty string rather than an option.
def Event.row (e : Event) : Row := ⟨e.name,e.expected.getD "",e.next⟩
def journalBytes (j : Journal) := encodeLog (j.reverse.map Event.row)

private theorem empty_expected {s : String} (h : s.isEmpty = true) : s = "" := by
  have zero := congrArg String.Pos.byteIdx (beq_iff_eq.mp h : s.endPos = 0)
  change s.utf8ByteSize = 0 at zero
  rcases s with ⟨_ | ⟨c,cs⟩⟩
  · rfl
  · simp [String.utf8ByteSize,String.utf8ByteSize.go] at zero
    have := c.utf8Size_pos
    omega

theorem journal_projection (v : View) :
    journalBytes v.log = encodeLog (v.rows.map Prod.fst) := by
  simp only [journalBytes,View.log,events,← List.map_reverse,List.reverse_reverse,List.map_map]
  apply congrArg encodeLog
  apply List.map_congr_left
  intro pair _
  obtain ⟨⟨name,expected,id⟩,s⟩ := pair
  by_cases empty : expected.isEmpty = true
  · rw [empty_expected empty]; rfl
  · simp [Event.row,bindEvent,Row.attach,empty]

theorem Proposal.projection (p : Proposal) : journalBytes (installed p) = p.bytes := by
  rw [← p.nextLog,journal_projection]
  simp [Proposal.nextView,Proposal.bytes]

-- A certificate for a journal independently of which version is live.
-- On a crash, the host may pick either one and lose other object files.
def Recoverable (f : Probe.Files) (j : Journal) : Prop :=
  ClosedLog f j ∧ ∃ v : View, v.log = j ∧ Grounded f v.rows ∧
    readLog (journalBytes j) = .ok (v.rows.map Prod.fst)

theorem Recoverable.grow {f g j} (cert : Recoverable f j) (keep : Extends f g) :
    Recoverable g j := by
  obtain ⟨closed,v,eq,old,decode⟩ := cert
  exact ⟨closed.grow keep,v,eq,fun pair mem => keep.auth (old pair mem),decode⟩

theorem Recoverable.from_read {f v refs} (read : Probe.inspect f openView = .ok v)
    (scan : Probe.inspect f v.audit = .ok refs) : Recoverable f v.log := by
  obtain ⟨data,disk,decode,targets⟩ := open_iff.mp read
  have bytes := Option.some.inj (disk.symm.trans (opened read).1)
  exact ⟨(audit_all scan).2,v,rfl,targets,by rw [journal_projection,← bytes]; exact decode⟩

theorem Recoverable.restart {f g j} (cert : Recoverable f j) (keep : Extends f g)
    (file : g "journal" = some (journalBytes j)) :
    ∃ v : View, v.log = j ∧ OnDisk g v ∧
      Probe.inspect g recoverPlan = .ok (.answer (jsonObject v.refs)) := by
  obtain ⟨closed,v,rfl,ground,read⟩ := cert.grow keep
  have disk : OnDisk g v := ⟨_,file,read,ground⟩
  exact ⟨v,rfl,disk,recover_iff.mpr ⟨v,disk,closed,rfl⟩⟩

-- Ready comes from the actual successful planner. Grounded is supplied
-- by fresh open (vacuous for init). The remaining assumptions are codec
-- bounds for rows including the appended one.
def Admitted (f : Probe.Files) (p : Proposal) :=
  Ready f p.prior p ∧ Grounded f p.prior.rows ∧ Fits "" ∧
    Encodable "" (p.nextView.rows.map Prod.fst)

theorem Admitted.installs {f p} (ok : Admitted f p) (old : ClosedLog f p.prior.log) :
    Recoverable (overlay f p.batch) (installed p) := by
  obtain ⟨good,ground,fits,rows⟩ := ok
  refine ⟨good.closed old,p.nextView,p.nextLog,good.grounded ground,?_⟩
  rw [p.projection]
  simpa [Proposal.nextView,Proposal.bytes] using log_exact fits rows

-- Before the first completed sync the executable can only be in the
-- object portion of Step.program. In particular no journal rename is legal.
theorem before_barrier {p : Proposal} {pre : List Step} (sep : Separate p.batch)
    (front : pre <+: Step.program p.batch p.bytes) (early : crossed pre = false) :
    ObjectsOnly pre := by
  let boundary := objectSteps p.batch ++ [Step.barrier "object directory sync failed"]
  have all : boundary <+: Step.program p.batch p.bytes :=
    (List.prefix_append boundary _).trans (List.prefix_append _ _)
  rcases List.prefix_or_prefix_of_prefix front all with before | after
  · intro step mem
    have input := before.subset mem
    rcases List.mem_append.mp input with obj | sync
    · exact objects_only sep step obj
    · obtain rfl := List.mem_singleton.mp sync
      have late : crossed pre = true := List.any_eq_true.mpr ⟨_,mem,rfl⟩
      simp [early] at late
  · have late : crossed pre = true :=
      List.any_eq_true.mpr ⟨.barrier "object directory sync failed",after.subset (by simp [boundary]),rfl⟩
    simp [early] at late

theorem recoverable_cuts {base f i d l} (run : FileSessions Admitted base f i d l)
    (initial : Recoverable f base.durable) (visible : Recoverable f base.live) :
    Recoverable d i.durable ∧ Recoverable d i.live ∧ Extends d l := by
  induction run with
  | start => exact ⟨initial,visible,.refl _⟩
  | @cut prev old live p pre kept _ same fresh ok front sub synced ih =>
    obtain ⟨durable,current,retain⟩ := ih
    cases yes : crossed pre with
    | false =>
      rw [unchanged (before_barrier fresh.separate front yes)]
      have keep := fresh.preserves sub
      exact ⟨durable,current,retain.trans keep⟩
    | true =>
      rw [synced yes]
      have full := (current.grow retain).grow (fresh.preserves (.refl _))
      have oldLive := (current.grow retain).1
      rw [same] at oldLive
      have next := ok.installs oldLive
      have past := durable.grow (retain.trans (fresh.preserves (.refl _)))
      rcases classify p prev fresh.separate front with eq | eq | eq | eq <;> rw [eq]
      · exact ⟨past,full,.refl _⟩
      · exact ⟨full,full,.refl _⟩
      · exact ⟨full,next,.refl _⟩
      · exact ⟨next,next,.refl _⟩
  | crash survives _ saved _ ih =>
    -- The durable set includes the objects of the visible journal even
    -- when the journal rename itself has not yet been synced.
    cases survives
    · exact ⟨ih.1.grow saved,ih.1.grow saved,.refl _⟩
    · exact ⟨ih.2.1.grow saved,ih.2.1.grow saved,.refl _⟩

theorem restart_recovery {base f i d l g} (run : FileSessions Admitted base f i d l)
    (initial : Recoverable f base.durable) (visible : Recoverable f base.live)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) :
    ∃ v : View, v.log = i.crash survives ∧ OnDisk g v ∧
      Probe.inspect g recoverPlan = .ok (.answer (jsonObject v.refs)) := by
  obtain ⟨stable,current,_⟩ := recoverable_cuts run initial visible
  have chosen : Recoverable d (i.crash survives) := by
    cases survives
    · exact stable
    · exact current
  exact chosen.restart saved file

-- Start immediately after a complete writer trace. Reopening and the
-- exact selected graph are now conclusions, including after later cuts.
theorem acknowledged_readback {p : Proposal} {dir t reply start f v path bytes i d l g}
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply))
    (ok : Admitted f p) (old : ClosedLog f p.prior.log)
    (first : Probe.inspect (overlay f p.batch) (View.cat v p.row.next path) = .ok bytes)
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives)))
    {fd trace result} (names : Probe.Names g)
    (run : Script.Runs (Probe.run fd (catPlan p.row.next path)) trace result)
    (io : Probe.Reads fd g trace) :
    reply = idLine p.row.next ∧ result = .ok (.answer bytes) ∧
      ∃ w : View, w.log = i.crash survives ∧
        Probe.inspect g recoverPlan = .ok (.answer (jsonObject w.refs)) := by
  have sep := ok.1.fresh.separate
  obtain ⟨_,_,_,synced⟩ := acknowledged_image sep ack start
  have image := ok.installs old
  obtain ⟨w,chosen,disk,scan⟩ := restart_recovery later (by rw [synced]; exact image)
    (by rw [synced]; exact image) survives saved file
  obtain ⟨out,answer⟩ := read_after_restart ack sep first later survives chosen disk saved names run io
  exact ⟨out,answer,w,chosen,scan⟩

end Tig
