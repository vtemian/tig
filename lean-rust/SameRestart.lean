import Reply

namespace Tig

private theorem expected_injective : Function.Injective expectedRead := by
  intro a b eq
  cases a <;> cases b <;> simp [expectedRead] at eq ⊢
  exact eq

-- Preserve absence as well as payloads. In particular "unknown key"
-- cannot turn into "unpublished snapshot" on a later invocation.
theorem later_answer {f g v w id path data} (old : ClosedLog f (View.log v))
    (prior : Probe.inspect f (v.cat id path) = expectedRead data)
    (inj : Function.Injective utf8) (limit : BoundedObjects f)
    (keep : Extends f g) (sub : v.log ⊆ View.log w) :
    Probe.inspect g (w.cat id path) = expectedRead data := by
  have pub : seen v.log id = true := by
    by_cases h : seen v.log id = true
    · exact h
    · rw [View.cat,published_only v id (Bool.eq_false_iff.mpr h)] at prior
      cases data with
      | some => contradiction
      | none =>
        have bad : "unpublished snapshot" = "unknown key" := Except.error.inj prior
        exact False.elim ((by decide : "unpublished snapshot" ≠ "unknown key") bad)
  have visible : seen w.log id = true := by
    obtain ⟨e,mem,key⟩ := List.any_eq_true.mp pub
    exact List.any_eq_true.mpr ⟨e,sub mem,key⟩
  have tree := old.published pub
  obtain ⟨s,auth,_⟩ := tree
  obtain ⟨actual,atPath,stored⟩ := (old.published pub).value auth path
  have first := atPath.located.query auth (old.published pub) stored inj limit (.refl _) pub
  have eq := expected_injective (first.symm.trans prior)
  subst actual
  exact atPath.located.query auth (old.published pub) stored inj limit keep visible

theorem Ready.previous {f v p dir t reply start i d l g}
    (ready : Ready f v p) (fits : ShortStrings)
    (opened : Probe.inspect f openView = .ok v)
    (old : ClosedLog f v.log)
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply))
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) :
    reply = idLine p.row.next ∧ Extends (overlay f p.batch) g ∧
    ∃ w, Probe.inspect g openView = .ok w ∧ v.log ⊆ w.log ∧ seen w.log p.row.next = true := by
  obtain ⟨out,keep,w,read,chosen,_,pub⟩ :=
    ready.reopened fits (.inr opened) old ack later survives saved file
  obtain ⟨more,eq⟩ := (after_receipt ack ready.fresh.separate later.projects.1 survives).suffix
  refine ⟨out,keep,w,read,?_,pub⟩
  rw [chosen,eq,installed,ready.prior]
  exact fun _ mem => List.mem_append_right _ (.tail _ mem)

def Readback (g : Probe.Files) (w : View) (id path : String) (data : Option Bytes) :=
  Probe.inspect g (w.cat id path) = expectedRead data ∧
  Reports g (.cat id path) (expectedRead data)

-- All four versions are queried in the SAME selected post-crash store.
-- The result retains the actual bytes, not just their object IDs.
theorem merge_readback {f v name expected incoming guard p}
    (opened : Probe.inspect f openView = .ok v)
    (old : ClosedLog f v.log)
    (ok : Probe.inspect f (v.mergeInto name expected incoming guard) = .ok p)
    (inj : Function.Injective utf8) (fits : ShortStrings) (limit : BoundedObjects (overlay f p.batch))
    {dir t reply start i d l g}
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply))
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) (names : Probe.Names g) :
    reply = idLine p.row.next ∧ ∃ w shared, Probe.inspect g openView = .ok w ∧
      (∀ id, Maximal v.log expected incoming id ↔ id = shared) ∧
      ∀ path, ∃ b x y z, Readback g w shared path b ∧ Readback g w expected path x ∧
        Readback g w incoming path y ∧ Readback g w p.row.next path z ∧ mergeData b x y = some z := by
  have ready := merge_ready old ok inj limit
  obtain ⟨out,keep,w,read,sub,pub⟩ := ready.previous fits opened old ack later survives saved file
  obtain ⟨shared,sole,all⟩ := merge_queries old ok inj limit keep pub
  refine ⟨out,w,shared,read,sole,?_⟩
  intro path
  have prior {key data} (h : Probe.inspect f (v.cat key path) = expectedRead data) :
      Readback g w key path data := by
    have grow := ready.fresh.preserves (List.Subset.refl _)
    have result := later_answer old h inj (limit.prior grow) (grow.trans keep) sub
    exact ⟨result,reports_cat names read result⟩
  obtain ⟨b,x,y,z,qb,qx,qy,merged,answer⟩ := all path
  exact ⟨b,x,y,z,prior qb,prior qx,prior qy,⟨answer,reports_cat names read answer⟩,merged⟩

theorem patch_readback {f v cmd name expected input p}
    (opened : Probe.inspect f openView = .ok v)
    (old : ClosedLog f v.log)
    (ok : Probe.inspect f (v.patch name expected (fun _ => EditCommand.parse cmd input)) = .ok p)
    (inj : Function.Injective utf8) (fits : ShortStrings) (limit : BoundedObjects (overlay f p.batch))
    {dir t reply start i d l g}
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply))
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) (names : Probe.Names g) :
    reply = idLine p.row.next ∧ ∃ w edits, Probe.inspect g openView = .ok w ∧
      cmd.parse input = .ok edits ∧ ∀ path, ∃ data, Readback g w p.row.next path data ∧
        match edits.lookup path with
        | some update => data = update
        | none => Readback g w expected path data := by
  have ready := patch_ready old ok inj limit
  obtain ⟨out,keep,w,read,sub,pub⟩ := ready.previous fits opened old ack later survives saved file
  obtain ⟨_,_,h⟩ := Probe.sequence ok
  obtain ⟨edits,parsed,_⟩ := Probe.sequence h
  rw [Probe.inspect_lift] at parsed
  refine ⟨out,w,edits,read,parsed,?_⟩
  intro path
  cases hit : edits.lookup path with
  | some update =>
    have answer := patch_query old ok parsed (EditCommand.distinct parsed)
      (lookup_member hit) inj limit keep pub
    exact ⟨update,⟨answer,reports_cat names read answer⟩,rfl⟩
  | none =>
    have absent : path ∉ edits.map Prod.fst := by
      intro mem
      obtain ⟨pair,member,eq⟩ := List.mem_map.mp mem
      exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp hit pair member) eq.symm
    obtain ⟨data,prior,answer⟩ := patch_retains old ok parsed absent inj limit keep pub
    have grow := ready.fresh.preserves (List.Subset.refl _)
    have original := later_answer old prior inj (limit.prior grow) (grow.trans keep) sub
    exact ⟨data,⟨answer,reports_cat names read answer⟩,original,reports_cat names read original⟩

end Tig
