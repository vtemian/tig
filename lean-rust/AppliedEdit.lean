import OrderedTrials

namespace Tig.Tx
open Numbered WireFrame Continuity

variable {dir last : UInt32} {ops load review t : Trace} {p : Proposal} {front : Bytes}
  {a b : Dictionary} {seed : a.Seeded} {sb : b.Seeded} {xs : List Trial}
  {ms : List Permit.Layout} {f g : Probe.Files} {ids : List Nat} {check : Meaning}

def AppliedEdit (dir : UInt32) (load t ops : Trace) (p : Proposal) (rs : List Entry)
    (ids : List Nat) (b : Dictionary) (sb : b.Seeded) (batch : List Permit.Candidate) :=
  ∀ (image : Trace → Probe.Files) (pre : Trace),
    Probe.Stable dir (image pre) load → Probe.Stable dir (image pre) t →
    Visibility.Honors image dir pre (Renames.ordered p.batch) ops →
    BoundedObjects (image (pre ++ ops)) → Closed (image pre) (p.prior.rows.map Prod.fst) →
    Projected b (image pre) (image (pre ++ ops)) rs ids
      (Permit.entry (b.index sb) p) (token (b.index sb) p.guardID) batch

theorem Fixed.project (h : Fixed dir front a seed t review p xs ms b sb)
    (cache : Cache dir load p.prior a seed ids) (rows : PreparedRows dir t p xs ms)
    (earlier : Probe.Stable dir f load) (stable : Probe.Stable dir f t)
    (stored : Post f g p check) (grow : Extends (overlay f p.batch) g)
    (limit : BoundedObjects g) (closed : Closed f (p.prior.rows.map Prod.fst)) :
    Projected b f g (entries (a.index seed) p.prior.rows.reverse) ids
      (Permit.entry (b.index sb) p) (token (b.index sb) p.guardID) (candidates b xs ms) := by
  have final : ClosedLog g (installed p) := by
    rw [← p.nextLog,← closed_iff]
    simpa [Proposal.nextView] using stored.1.preserves closed
  obtain ⟨space,keep,covered⟩ := Dictionary.both ((closed_iff _ _).mp closed) final b sb
  obtain ⟨prior,next⟩ := covered space (fun _ _ h => h)
  have recovered := h.recover cache earlier stored.1.extendsFiles keep prior
  obtain ⟨db,made,hit⟩ := rows prior (next p.event (.head _))
    (fun x mem => (h.names x mem).keep keep) stable grow limit recovered.1
  exact ⟨space,Dictionary.respects keep,recovered,h.apply keep stored.2.1 recovered.2.2.2.1
    (Grant.backing grow made.backed) made.prepared hit⟩

theorem installed_overlay {image : Trace → Probe.Files} {pre : Trace} {pending : Batch}
    (staged : Probe.Stage dir t [] pending) (reads : Probe.Stable dir (image pre) t)
    (host : Visibility.Honors image dir pre (Renames.ordered pending) ops) :
    image (pre ++ ops) = overlay (image pre) pending := by
  have fresh := (staged.2 _ reads (Fresh.empty _)).1
  have perm : (Renames.ordered pending).Perm pending := List.mergeSort_perm _ _
  exact (host.exact_image ((perm.symm.map Prod.fst).nodup fresh.unique)).trans
    (Renames.permute perm fresh.unique _)

-- The cache IDs, trial list, approval, final token table and object
-- trace are all fixed outside the quantifier over storage histories.
theorem applied_edit {row guard} (cache : Cache dir load p.prior a seed ids)
    (made : Prepared dir p.prior row guard t p.batch check)
    (yes : Publication.Approved dir p.prior p.batch row guard review p)
    (trials : OrderedTrials dir (t ++ review) p xs ms)
    (h : Fixed dir front a seed (t ++ review) review p xs ms b sb)
    (done : Step.Completed dir 0 (objectSteps p.batch) ops last) :
    AppliedEdit dir load (t ++ review) ops p (entries (a.index seed) p.prior.rows.reverse)
      ids b sb (candidates b xs ms) := by
  intro image pre earlier stable host limit closed
  have prior := (stable.split made.1.1 yes.2.2.2.2.1.2.1.walk).1
  have tip : Tip p.prior row := by rw [← yes.2.2.1]; exact h.extended.current
  have placed := made.shows yes done tip image pre stable host limit
  exact h.project cache trials.rows earlier stable placed
    (by rw [installed_overlay made.1 prior host]; exact Extends.refl _) limit closed

end Tig.Tx
