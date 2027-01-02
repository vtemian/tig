import WriterReceipt

namespace Tig.Tx
open Numbered WireFrame Continuity

variable {dir last : UInt32} {load ops t replay rest : Trace} {p : Proposal} {v : View}
  {a : Dictionary} {seed : a.Seeded} {ids : List Nat} {front : Bytes}
  {name id other : String} {g : Option String} {changes : Changes} {batch : Batch}
  {xs : List Trial}

def StoredAt (dir : UInt32) (t ops : Trace) (p : Proposal) :=
  ∀ (image : Trace → Probe.Files) (pre : Trace), Probe.Stable dir (image pre) t →
    Visibility.Honors image dir pre (Renames.ordered p.batch) ops →
    Extends (image pre) (image (pre ++ ops)) ∧
    image (pre ++ ops) = overlay (image pre) p.batch ∧
    Authenticated (image (pre ++ ops)) p.row.next p.target

theorem stored_at {before read} (stage : Probe.Stage dir before [] p.batch)
    (target : Probe.Decoded dir p.batch p.row.next readSnapshot read (.ok p.target))
    (done : Step.Completed dir 0 (objectSteps p.batch) ops last) :
    StoredAt dir (before ++ read) ops p := by
  intro image pre stable host
  have early := (stable.split stage.1 target.walk).1
  have actual := installed_overlay stage early host
  obtain ⟨keep,eq,auth⟩ := Probe.stored stage target done _ stable
  rw [← eq] at actual
  rw [actual]
  exact ⟨keep,eq,auth⟩

def SubmittedAt (dir : UInt32) (t ops : Trace) (p : Proposal) (raw : Bytes) :=
  StoredAt dir t ops p ∧ ∀ f, Probe.Stable dir f t → snapshot p.target = raw

theorem submitted_at {before read raw} (stage : Probe.Produced dir before [] p.batch p.row.next raw)
    (target : Probe.Decoded dir p.batch p.row.next readSnapshot read (.ok p.target))
    (done : Step.Completed dir 0 (objectSteps p.batch) ops last) :
    SubmittedAt dir (before ++ read) ops p raw :=
  ⟨stored_at stage.1 target done,(Probe.submitted stage target done).2⟩

theorem material_bytes {dirty tree} (blobs : Trial.Series dir [] xs batch)
    (made : Grant.Material dir id other batch changes t p dirty tree)
    (done : Step.Completed dir 0 (objectSteps p.batch) ops last) :
    SubmittedAt dir (xs.flatMap Trial.calls ++ t) ops p (snapshot ⟨id,other,sortedByKey tree⟩) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,root,inputs,_,saved,checked,ran,read⟩ := made
  have produced := (Probe.series blobs).prepare ((Probe.Stage.unchanged root.walk).prepare
    ((Probe.Stage.unchanged inputs.walk).prepare
      (saved.stage.prepare ((Probe.Stage.unchanged checked.walk).prepare (Probe.propose ran)))))
  simpa only [List.append_assoc] using submitted_at produced read done

def Effects (dir : UInt32) (load t ops : Trace) (p : Proposal) (check : Meaning) :=
  ∀ (image : Trace → Probe.Files) (pre : Trace), Probe.Stable dir (image pre) t →
    Visibility.Honors image dir pre (Renames.ordered p.batch) ops →
    BoundedObjects (image (pre ++ ops)) →
    Post (image pre) (image (pre ++ ops)) p check ∧
    (Closed (image pre) (p.prior.rows.map Prod.fst) → Probe.Stable dir (image pre) load →
      Power.Retained (image (pre ++ ops)) p.bytes p.row.name p.row.expected p.row.next)

-- The manifest reads in a merge precede this suffix. They are needed for
-- readback of the three inputs, but not for retention or disk projection.
def IssuedEdit (dir : UInt32) (v : View) (load ops : Trace) (a : Dictionary) (seed : a.Seeded)
    (ids : List Nat) (front : Bytes) (name id other : String) (g : Option String)
    (xs : List Trial) (batch : Batch) (changes : Changes) (t : Trace) (p : Proposal) :=
  let before := xs.flatMap Trial.calls
  let work := before ++ t
  p.prior = v ∧ p.row = ⟨name,id,p.row.next⟩ ∧ p.guardID = g ∧
  (g = none ∨ g = some p.row.next) ∧ Probe.Walk dir work ∧
  Effects dir load work ops p (EditFacts dir before batch id other g changes) ∧
  ∃ pre review dirty tree ys, ∃ (b : Dictionary) (sb : b.Seeded),
    let target : Snapshot := ⟨id,other,sortedByKey tree⟩
    let layouts := xs.map (Grant.blob ∘ Trial.raw) ++ (Permit.slots dirty ++ [Grant.tip target])
    t = pre ++ review ∧ EditDecision.Ready dir v id other g batch changes pre p.batch p.row.next ∧
    Publication.Approved dir v p.batch ⟨name,id,p.row.next⟩ g review p ∧
    Aligned dirty ∧ address (snapshot target) = p.row.next ∧
    Grant.Material dir id other batch changes t p dirty tree ∧
    SubmittedAt dir work ops p (snapshot target) ∧
    Fixed dir front a seed work review p (xs ++ ys) layouts b sb ∧
    AppliedEdit dir load work ops p (entries (a.index seed) v.rows.reverse) ids b sb
      (candidates b (xs ++ ys) layouts)

theorem issued_edit (opened : Opened dir v replay load a seed ids front)
    (valid : hexWord 64 id = true) (blobs : Trial.Series dir [] xs batch)
    (encoded : ∀ x ∈ xs, ∃ bytes, x.raw = tagged "blob" bytes)
    (accepted : EditDecision.Accepted dir v name id other g batch changes t p)
    (sent : Receipt dir p ops rest) :
    IssuedEdit dir v load ops a seed ids front name id other g xs batch changes t p := by
  obtain ⟨assembled,pre,review,rfl,ready,yes⟩ := accepted
  have prior := yes.1
  subst v
  obtain ⟨last,done⟩ := sent.objects
  obtain ⟨dirty,tree,ys,aligned,hash,material,trials⟩ := edit_trials blobs encoded assembled
  obtain ⟨b,sb,fixed⟩ := trials.approve opened.old yes (by simp [valid])
  have made := built (name := name) valid (Probe.series blobs) ready.1 ready.2.1
  have bytes := material_bytes blobs material done
  have scripted := made.1.1.join yes.2.2.2.2.1.2.1.walk
  rw [List.append_assoc] at scripted
  refine ⟨rfl,yes.2.2.1,yes.2.2.2.1,ready.2.1,scripted,?_,pre,review,dirty,tree,ys,
    b,sb,rfl,ready,yes,aligned,hash,material,bytes,fixed,?_⟩
  · intro image start stable host limit
    rw [← List.append_assoc] at stable
    have tip : Tip p.prior ⟨name,id,p.row.next⟩ := by
      rw [← yes.2.2.1]
      exact fixed.extended.current
    have placed := made.shows yes done tip image start stable host limit
    exact ⟨placed,fun closed earlier =>
      Power.retained fixed.update placed.1 closed (opened.ground _ earlier)⟩
  · rw [← List.append_assoc] at trials fixed ⊢
    exact applied_edit opened.cache made yes trials fixed done

end Tig.Tx
