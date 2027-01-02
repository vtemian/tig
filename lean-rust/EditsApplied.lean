import Witness

namespace Tig.Numbered.Grant
open Graph Dictionary

-- One extended dictionary describes the actual staging calls, wire
-- fields, old index, every prepared row and the authorized new index.
def Certified (dir : UInt32) (t : Trace) (f : Probe.Files) (p : Proposal) :=
  ∀ a : Dictionary, a.Seeded → ∃ d, a.Keeps d ∧
    ∀ c, d.Keeps c → ∃ seed, Witness dir t c seed f p

theorem Certified.within {dir t u f p} (h : Certified dir t f p) (sub : t.Sublist u) :
    Certified dir u f p := by
  intro a seed
  obtain ⟨d,more,all⟩ := h a seed
  refine ⟨d,more,fun c keep => ?_⟩
  obtain ⟨good,w⟩ := all c keep
  exact ⟨good,w.within sub⟩

theorem layouts {target : Snapshot} {next : String} {dirty : Dirty} (aligned : Aligned dirty)
    (hash : address (snapshot target) = next) (xs : List Trial) :
    ∀ m ∈ xs.map (blob ∘ Trial.raw) ++ (Permit.slots dirty ++ [tip target]), m.Valid next := by
  intro m mem
  simp only [List.mem_append,List.mem_map,List.mem_singleton] at mem
  rcases mem with ⟨x,_,rfl⟩ | middle | rfl
  · simp [Permit.Layout.Valid,blob,shape]
  · obtain ⟨item,h,done⟩ := List.mem_filterMap.mp middle
    split at done
    · contradiction
    · next ne =>
      cases done
      simp at ne
      simp only [Permit.Layout.Valid,List.length_map,List.all_eq_true,List.forall_mem_map]
      refine ⟨by simp [shape,ne],fun e he => ?_,by simp⟩
      simp [link,← slot_number,aligned item h e he]
  · simp [tip,Permit.Layout.Valid,shape,List.all_eq_true,link,hash]

-- No Prepared, candidate validity, numeric authorization, observed
-- target, or namespace hypotheses at the boundary of this theorem.
theorem applied_edit {dir xs b id other changes t f p}
    (admitP : Admitted f p) (closed : ClosedLog f p.prior.log)
    (limit : BoundedObjects (overlay f p.batch))
    (blobs : Trial.Series dir [] xs b)
    (encoded : ∀ x ∈ xs, ∃ bytes, x.raw = tagged "blob" bytes)
    (built : Probe.Built dir p.prior id other b changes t p)
    (stable : Probe.Stable dir f (xs.flatMap Trial.calls ++ t)) :
    Certified dir (xs.flatMap Trial.calls ++ t) f p := by
  have seen : Tig.seen p.prior.log id = true := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,found,_⟩ := built
    exact found
  have stage : Probe.Stage dir t b p.batch := by
    obtain ⟨_,_,_,eq,produced,target⟩ := built.edit
    rw [eq]
    exact produced.1.then_stage (.unchanged target.walk)
  obtain ⟨before,after⟩ := stable.split (Probe.series blobs).1 stage.1
  have grow := (stage.2 f after ((Probe.series blobs).2 f before (Fresh.empty f)).1).2
  intro a seed
  have added : a.Keeps (Trial.number a xs) := (Trial.tagged seed blobs.all).1
  obtain ⟨d,more,all⟩ := evidence admitP closed limit _ (seed.grow added)
  refine ⟨d,added.trans more,fun c keep => ?_⟩
  obtain ⟨sc,h⟩ := all c keep
  obtain ⟨_,first⟩ := files blobs (registered seed blobs.all (more.trans keep))
    encoded before grow h.initial
  obtain ⟨dirty,tree,ys,aligned,hash,_,series,calls,same,applyEdit⟩ := edit built
  obtain ⟨_,new,made,hit⟩ :=
    applyEdit (h.prior.seen seen) h.target after (Extends.refl _) limit first
  have alignedRaw : xs.map Trial.raw = (xs.map (blob ∘ Trial.raw)).map Permit.Layout.raw := by
    simp [Function.comp_def,blob]
  refine ⟨sc,witness (new := new) h (blobs.join series) ?_ ?_ (layouts aligned hash xs) ?_ hit⟩
  · rw [List.flatMap_append]
    exact (List.Sublist.refl _).append calls
  · rw [List.map_append,List.map_append,← alignedRaw,same]
  · rw [combine alignedRaw]
    exact made

theorem patch {dir name id parse t f p} (ok : Admitted f p) (closed : ClosedLog f p.prior.log)
    (limit : BoundedObjects (overlay f p.batch))
    (run : Script.Runs ((View.patch p.prior name id parse).run dir) t (.ok p))
    (stable : Probe.Stable dir f t) : Certified dir t f p := by
  have trace := Probe.patch_trace run
  unfold Probe.PatchTrace at trace
  split at trace
  · cases trace; contradiction
  split at trace
  · cases trace; contradiction
  · next edits _ =>
    rcases trace with ⟨_,bad,_⟩ | ⟨xs,b,tail,rfl,series,same,done⟩
    · contradiction
    apply applied_edit ok closed limit series _ done.built stable
    intro x h
    have mem := List.mem_map_of_mem (f := Trial.raw) h
    rw [same] at mem
    obtain ⟨⟨_,_ | data⟩,_,eq⟩ := List.mem_filterMap.mp mem
    · contradiction
    · exact ⟨data,(Option.some.inj eq).symm⟩

theorem merge {dir name id other guard t f p} (ok : Admitted f p)
    (closed : ClosedLog f p.prior.log) (limit : BoundedObjects (overlay f p.batch))
    (run : Script.Runs ((View.mergeInto p.prior name id other guard).run dir) t (.ok p))
    (stable : Probe.Stable dir f t) : Certified dir t f p := by
  have trace := Probe.merge_trace run
  unfold Probe.MergeTrace at trace
  split at trace
  · cases trace; contradiction
  split at trace
  · cases trace; contradiction
  split at trace
  · cases trace; contradiction
  rcases trace with ⟨_,bad,_⟩ | ⟨_,baseRead,_,rfl,baseRun,rest⟩
  · contradiction
  rcases rest with ⟨_,bad,_⟩ | ⟨_,left,_,rfl,leftRun,rest⟩
  · contradiction
  rcases rest with ⟨_,bad,_⟩ | ⟨_,right,tail,rfl,rightRun,rest⟩
  · contradiction
  split at rest
  · cases rest; contradiction
  have made := Probe.EditTrace.built rest
  obtain ⟨_,_,_,eq,stage,target⟩ := made.edit
  have walk : Probe.Walk dir tail := eq.symm ▸ stage.1.1.join target.walk
  have prior := ((Probe.walk baseRun).join (Probe.walk leftRun)).join (Probe.walk rightRun)
  rw [← List.append_assoc,← List.append_assoc] at stable ⊢
  have clean := (stable.split prior walk).2
  have out := applied_edit ok closed limit (.nil []) (by simp) made clean
  exact out.within (List.sublist_append_right _ _)

end Tig.Numbered.Grant
