import FixedDisk

namespace Tig.Tx
open Numbered

variable {dir : UInt32} {t : Trace} {p : Proposal} {xs : List Trial} {ms : List Permit.Layout}

-- Resolve the prepared rows in any compatible interpretation of the
-- old and final images, keeping the original layout and trial lists.
def PreparedRows (dir : UInt32) (t : Trace) (p : Proposal) (xs : List Trial)
    (ms : List Permit.Layout) :=
  ∀ {space : Dictionary} {f g rs}, space.CoversGraph f p.prior.log → space.Root g p.row.next →
    (∀ x ∈ xs, space.Named x.key) → Probe.Stable dir f t → Extends (overlay f p.batch) g →
    BoundedObjects g → Layers.Backed (space.available f) (baseDB space f g rs) →
    ∃ db, Grant.Prefix space f g (baseDB space f g rs) p.batch (candidates space xs ms) db ∧
      Grant.Present space db p.row.next

structure OrderedTrials (dir : UInt32) (t : Trace) (p : Proposal) (xs : List Trial)
    (ms : List Permit.Layout) : Prop where
  steps : Trial.Series dir [] xs p.batch
  part : (xs.flatMap Trial.calls).Sublist t
  same : xs.map Trial.raw = ms.map Permit.Layout.raw
  valid : ∀ m ∈ ms, m.Valid p.row.next
  rows : PreparedRows dir t p xs ms

theorem edit_trials {id other b changes}
    (blobs : Trial.Series dir [] xs b)
    (encoded : ∀ x ∈ xs, ∃ bytes, x.raw = tagged "blob" bytes)
    (built : Probe.Built dir p.prior id other b changes t p) :
    ∃ dirty tree ys, Aligned dirty ∧
      let target : Snapshot := ⟨id,other,sortedByKey tree⟩
      address (snapshot target) = p.row.next ∧
      Grant.Material dir id other b changes t p dirty tree ∧
      OrderedTrials dir (xs.flatMap Trial.calls ++ t) p (xs ++ ys)
        (xs.map (Grant.blob ∘ Trial.raw) ++ (Permit.slots dirty ++ [Grant.tip target])) := by
  obtain ⟨dirty,tree,ys,aligned,hash,material,series,calls,same,applyEdit⟩ := Grant.edit built
  have raw : xs.map Trial.raw = (xs.map (Grant.blob ∘ Trial.raw)).map Permit.Layout.raw := by
    simp [Function.comp_def,Grant.blob]
  refine ⟨dirty,tree,ys,aligned,hash,material,blobs.join series,?_,?_,Grant.layouts aligned hash xs,?_⟩
  · rw [List.flatMap_append]
    exact (List.Sublist.refl _).append calls
  · rw [List.map_append,List.map_append,← raw,same]
  intro space f g rs graph target names stable grow limit backing
  have live : seen p.prior.log id = true := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,found,_⟩ := built
    exact found
  have stage : Probe.Stage dir t b p.batch := by
    obtain ⟨_,_,_,eq,produced,read⟩ := built.edit
    rw [eq]
    exact produced.1.then_stage (.unchanged read.walk)
  obtain ⟨before,after⟩ := stable.split (Probe.series blobs).1 stage.1
  obtain ⟨fresh,first⟩ := (Probe.series blobs).2 f before (Fresh.empty f)
  have later := (stage.2 f after fresh).2.trans grow
  have all := (Fresh.empty f).preserves (List.Subset.refl _)
  have initial := Grant.start rs (all.trans (first.trans later)) backing
  obtain ⟨_,fileRows⟩ := Grant.files blobs (fun x mem => names x (List.mem_append_left _ mem))
    encoded before later initial
  obtain ⟨_,db,made,hit⟩ := applyEdit (graph.seen live) target after grow limit fileRows
  refine ⟨db,?_,hit⟩
  rw [candidates,Grant.combine raw]
  exact made

theorem OrderedTrials.approve {a : Dictionary} {seed : a.Seeded} {front row g review}
    (trials : OrderedTrials dir t p xs ms) (old : Prefix p.prior front a seed)
    (yes : Publication.Approved dir p.prior p.batch row g review p)
    (syntaxOk : (row.expected.isEmpty || hexWord 64 row.expected) = true) :
    ∃ (b : Dictionary) (sb : b.Seeded), Fixed dir front a seed t review p xs ms b sb :=
  fixed_approval old yes syntaxOk trials.steps trials.part trials.same trials.valid

end Tig.Tx
