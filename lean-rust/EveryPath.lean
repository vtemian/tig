import Retention
import PatchCLI

namespace Tig

def ValueAt (f : Probe.Files) (s : Snapshot) (path : String) (data : Option Bytes) :=
  OriginalAt f s.tree path (data.map blobKey) ∧
  ∀ bs, data = some bs → Backed f [] (blobKey bs) (tagged "blob" bs)

-- Total even for an absent key or an empty blob. No successful cat is assumed.
theorem TreeBacked.value {f key s} (closed : TreeBacked f key)
    (auth : Authenticated f key s) (path : String) :
    ∃ data, ValueAt f s path data := by
  obtain ⟨parent,a,edges⟩ := closed
  have eq := a.same auth
  subst parent
  cases edge : s.tree.lookup (slot path) with
  | none => exact ⟨none,.inl ⟨edge,rfl⟩,by simp⟩
  | some b =>
    obtain ⟨items,obj,read,_,all⟩ := edges _ (lookup_member edge)
    cases hit : items.lookup path with
    | none => exact ⟨none,.inr ⟨b,items,edge,obj,read,hit⟩,by simp⟩
    | some id =>
      obtain ⟨bs,back⟩ := (all _ (lookup_member hit)).2
      have digest : blobKey bs = id := back.2.1
      subst id
      exact ⟨some bs,.inr ⟨b,items,edge,obj,read,hit⟩,by intro _ h; cases h; exact back⟩

theorem BoundedObjects.prior {f g} (limit : BoundedObjects g) (keep : Extends f g) :
    BoundedObjects f := fun k b valid h => limit k b valid (keep k b valid h)

theorem read_parent {f v key s} (h : Probe.inspect f (View.root v key) = .ok s) :
    seen v.log key = true ∧ Authenticated f key s := by
  unfold View.root at h
  split at h
  · exact ⟨by assumption,snapshot_auth h⟩
  · contradiction

theorem patch_retains {f v name expected parse p edits path g w}
    (old : ClosedLog f (View.log v))
    (planned : Probe.inspect f (View.patch v name expected parse) = .ok p)
    (parsed : parse () = .ok edits) (untouched : path ∉ edits.map Prod.fst)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch))
    (keep : Extends (overlay f p.batch) g) (pub : seen (View.log w) p.row.next = true) :
    ∃ data, Probe.inspect f (v.cat expected path) = expectedRead data ∧
      Probe.inspect g (w.cat p.row.next path) = expectedRead data := by
  have ready := patch_ready old planned inj limit
  obtain ⟨_,_,h⟩ := Probe.sequence planned
  obtain ⟨_,read,h⟩ := Probe.sequence h
  rw [Probe.inspect_lift,parsed] at read
  cases read
  obtain ⟨⟨_,_⟩,stage,edit⟩ := Probe.sequence h
  obtain ⟨s,root,_⟩ := Probe.sequence edit
  obtain ⟨seenID,auth⟩ := read_parent root
  have parent := old.published seenID
  obtain ⟨data,whereAt,stored⟩ := parent.value auth path
  obtain ⟨fresh,_,same⟩ := patch_fresh (.empty _) stage
  have kept := ready.fresh.preserves (List.Subset.refl _)
  have loc := edit_retains fresh parent edit inj limit auth whereAt (same ▸ untouched)
  exact ⟨data,whereAt.located.query auth parent stored inj (limit.prior kept) (.refl _) seenID,
    loc.query ready.target ready.tree (fun bs eq => kept.backed (stored bs eq)) inj limit keep pub⟩

theorem Ready.reopened {f v p dir t reply start i d l g}
    (ready : Ready f v p) (fits : ShortStrings)
    (source : v = .blank ∨ Probe.inspect f openView = .ok v)
    (old : ClosedLog f v.log)
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply))
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) :
    reply = idLine p.row.next ∧ Extends (overlay f p.batch) g ∧
      ∃ w, Probe.inspect g openView = .ok w ∧ w.log = i.crash survives ∧
        p.event ∈ w.log ∧ seen w.log p.row.next = true := by
  have admitted := ready.admitted fits source old
  have sep := ready.fresh.separate
  obtain ⟨_,_,_,synced⟩ := acknowledged_image sep ack start
  have image := admitted.installs (by rw [ready.prior]; exact old)
  obtain ⟨w,chosen,disk,_⟩ := restart_recovery later (by rw [synced]; exact image)
    (by rw [synced]; exact image) survives saved file
  obtain ⟨sessions,keep,_⟩ := later.projects
  obtain ⟨out,mem,_⟩ := no_lost_receipt ack sep sessions survives
  rw [← chosen] at mem
  exact ⟨out,keep.trans saved,w,open_iff.mpr disk,chosen,mem,
    List.any_eq_true.mpr ⟨p.event,mem,by simp [Proposal.event,Row.attach]⟩⟩

theorem later_cat {f w id path data fd trace result}
    (opened : Probe.inspect f openView = .ok w)
    (answer : Probe.inspect f (w.cat id path) = expectedRead data) (names : Probe.Names f)
    (run : Script.Runs (Probe.run fd (catPlan id path)) trace result)
    (reads : Probe.Reads fd f trace) : result = catReply data := by
  rw [← Probe.reads_refine _ names run reads]
  unfold catPlan
  rw [Probe.inspect_bind, opened]
  change Probe.inspect f (w.cat id path >>= _) = _
  rw [Probe.inspect_bind,answer]
  cases data <;> rfl

-- All paths, including untouched paths in an edited slot and every path
-- for an empty patch. The fallback is the old authenticated query.
theorem EditCommand.every_path {cmd name expected input f writer before p}
    (names : Probe.Names f)
    (planRun : Script.Runs (Probe.run writer (EditCommand.plan cmd name expected input)) before (.ok (.publish p)))
    (reads : Probe.Reads writer f before)
    (healthy : ∀ v, Probe.inspect f openView = .ok v → ClosedLog f v.log)
    (inj : Function.Injective utf8) (fits : ShortStrings) (limit : BoundedObjects (overlay f p.batch))
    {t reply start i d l g}
    (ack : Script.Runs (finish writer (.ok (.publish p))) t (.ok reply))
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) (freshNames : Probe.Names g) :
    reply = idLine p.row.next ∧ ∃ v edits, Probe.inspect f openView = .ok v ∧
      cmd.parse input = .ok edits ∧ ∀ path, ∃ data,
        (match edits.lookup path with
        | some update => data = update
        | none => Probe.inspect f (v.cat expected path) = expectedRead data) ∧
        ∀ fd trace result, Script.Runs (Probe.run fd (catPlan p.row.next path)) trace result →
          Probe.Reads fd g trace → result = catReply data := by
  obtain ⟨v,opened,rest⟩ := Probe.sequence (Probe.reads_refine _ names planRun reads)
  obtain ⟨_,planned,out⟩ := Probe.sequence rest
  cases out
  obtain ⟨_,_,h⟩ := Probe.sequence planned
  obtain ⟨edits,read,_⟩ := Probe.sequence h
  rw [Probe.inspect_lift] at read
  have old := healthy v opened
  have ready := patch_ready old planned inj limit
  obtain ⟨receipt,keep,w,openW,_,_,pub⟩ :=
    ready.reopened fits (.inr opened) old ack later survives saved file
  refine ⟨receipt,v,edits,opened,read,?_⟩
  intro path
  cases hit : edits.lookup path with
  | some update =>
    have answer := patch_query old planned read (EditCommand.distinct read)
      (lookup_member hit) inj limit keep pub
    exact ⟨update,rfl,fun _ _ _ => later_cat openW answer freshNames⟩
  | none =>
    have absent : path ∉ edits.map Prod.fst := by
      intro mem
      obtain ⟨pair,member,eq⟩ := List.mem_map.mp mem
      exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp hit pair member) eq.symm
    obtain ⟨data,prior,answer⟩ := patch_retains old planned read absent inj limit keep pub
    exact ⟨data,prior,fun _ _ _ => later_cat openW answer freshNames⟩

end Tig
