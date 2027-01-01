import WriterCut

namespace Tig.Power
open Tx Numbered Continuity

abbrev Version := Bytes × Probe.Files
abbrev State := Version × Version

def settled (v : Version) : State := (v,v)
def replaced (prior next : Version) (sync : Bool) : State :=
  if sync then settled next else (prior,next)

-- Ordered pairs are the last successful directory sync and the version
-- visible under lock. A cut can select either, including after a lost reply.
inductive Change (s : State) : State → Prop where
  | quiet : Change s s
  | flushed {f} : Extends s.2.2 f → Change s (settled (s.2.1,f))
  | published {f g p dir front a seed calls review} :
      Extends s.2.2 f → readLog s.2.1 = .ok (p.prior.rows.map Prod.fst) →
      Written dir front a seed calls review p → Installed f g p → (sync : Bool) →
      Change s (replaced (s.2.1,g) (p.bytes,g) sync)
  | prior : Change s (settled s.1)
  | live : Change s (settled s.2)

inductive Run (start : Version) : State → Prop where
  | initial : Run start (settled start)
  | more {s t} : Run start s → Change s t → Run start t

def Follows (start v : Version) := History start.1 start.2 v.1 v.2

theorem both {start s} (past : Run start s) : Follows start s.1 ∧ Follows start s.2 := by
  induction past with
  | initial => exact ⟨.stop,.stop⟩
  | more _ step ih =>
    cases step with
    | quiet => exact ih
    | prior => exact ⟨ih.1,ih.1⟩
    | live => exact ⟨ih.2,ih.2⟩
    | flushed grow => exact ⟨History.unchanged ih.2 grow,History.unchanged ih.2 grow⟩
    | published grow read written files sync =>
      have old := History.unchanged ih.2 grow
      have new := History.publish old read written.2.1 files
      cases sync
      · exact ⟨old.unchanged files.extendsFiles,new⟩
      · exact ⟨new,new⟩

-- The effect is chosen from the transaction alone. The prefix 'before'
-- in the image argument can include any earlier calls and journal replay.
inductive Phase where
  | idle
  | halted (reads ops : Trace) (kept : Batch) (sync : Bool)
  | published (reads ops : Trace) (p : Proposal) (sync : Bool)

def advance (image : Trace → Probe.Files) (before : Trace) (s : State) : Phase → State
  | .idle => s
  | .halted reads ops _ sync =>
    if sync then settled (s.2.1,image (before ++ reads ++ ops)) else s
  | .published reads ops p sync =>
    let f := image (before ++ reads ++ ops)
    replaced (s.2.1,f) (p.bytes,f) sync

theorem first_sync (image before s reads ops kept sync) :
    advance image before s (.halted reads ops kept sync) =
      if sync then settled (s.2.1,image (before ++ reads ++ ops)) else s := rfl

theorem publication (image before s reads ops p sync) :
    let f := image (before ++ reads ++ ops)
    advance image before s (.published reads ops p sync) =
      (if sync then (p.bytes,f) else (s.2.1,f), (p.bytes,f)) := by
  cases sync <;> rfl

def Compatible (image : Trace → Probe.Files) (dir : UInt32) (before t : Trace) : Phase → Prop
  | .idle => Extends (image before) (image (before ++ t))
  | .halted reads ops kept _ =>
    let ready := before ++ reads
    Extends (image before) (image ready) ∧ Probe.Stable dir (image ready) reads ∧
    Visibility.Honors image dir ready kept ops ∧ Extends (image (ready ++ ops)) (image (before ++ t))
  | .published reads ops p _ =>
    let ready := before ++ reads
    Extends (image before) (image ready) ∧ Probe.Stable dir (image ready) reads ∧
    Visibility.Honors image dir ready (Renames.ordered p.batch) ops ∧
    BoundedObjects (image (ready ++ ops)) ∧ Extends (image (ready ++ ops)) (image (before ++ t))

def Attempt (dir : UInt32) (v : View) (front : Bytes) (a : Dictionary) (seed : a.Seeded)
    (name id : String) (reads : Trace) (p : Proposal) :=
  p.prior = v ∧ p.row.name = name ∧ p.row.expected = id ∧ Probe.Stage dir reads [] p.batch ∧
  ∃ pre review, reads = pre ++ review ∧ Written dir front a seed reads review p

inductive Effect (dir : UInt32) (v : View) (front : Bytes) (a : Dictionary) (seed : a.Seeded)
    (name id : String) (t : Trace) (answer : Answer) (check : Meaning) : Phase → Prop where
  | idle : ReadOnly dir t answer → Effect dir v front a seed name id t answer check .idle
  | halted {p reads ops kept suffix fd pre s rest mid tail final} :
      Failed answer → Attempt dir v front a seed name id reads p →
      t = reads ++ (ops ++ suffix) → Visibility.Segment p dir kept ops suffix fd →
      visibleSteps p = Renames.replacements kept ++ (pre ++ s::rest) →
      suffix = mid ++ tail → Step.Completed dir fd pre mid final →
      Step.Stopped dir final (s::rest) tail →
      Effect dir v front a seed name id t answer check (.halted reads ops kept (crossed pre))
  | published {p reads ops first journal tail mid last} :
      Attempt dir v front a seed name id reads p →
      t = reads ++ (ops ++ (⟨.sync,dir,[]⟩,first)::(journal ++ tail)) →
      Step.Completed dir 0 (objectSteps p.batch) ops mid → first.errno = 0 →
      Step.Completed dir mid (Step.replace "journal" p.bytes) journal last →
      Step.Replacement.Installed dir "journal" p.bytes journal last →
      Response dir p tail answer → Shows dir reads ops p check →
      Effect dir v front a seed name id t answer check (.published reads ops p (Recording.confirmed tail))

variable {dir : UInt32} {v : View} {front : Bytes} {a : Dictionary} {seed : a.Seeded}
  {name id : String} {t : Trace} {answer : Answer} {check : Meaning} {phase : Phase}

theorem classify (call : Showing dir v front a seed name id t answer check) :
    ∃ phase, Effect dir v front a seed name id t answer check phase := by
  rcases call with read | ⟨l,r,u,p,rfl,prior,ref,expected,stage,written,last⟩
  · exact ⟨_,.idle read⟩
  have tried : Attempt dir v front a seed name id (l ++ r) p :=
    ⟨prior,ref,expected,stage,l,r,rfl,written⟩
  rcases last with ⟨failed,kept,ops,suffix,fd,rfl,seg⟩ | ⟨ops,vis,post⟩
  · obtain ⟨_,_,_,_,_,_,eq,parts,done,halt⟩ := seg.2.2.2
    exact ⟨_,.halted failed tried rfl seg eq parts done halt⟩
  · obtain ⟨_,_,_,_,_,rfl,objects,first,journal,actual,response⟩ := vis
    exact ⟨_,.published tried rfl objects first journal actual response post⟩

theorem transition (effect : Effect dir v front a seed name id t answer check phase)
    (image : Trace → Probe.Files) (before : Trace) (s : State)
    (read : readLog s.2.1 = .ok (v.rows.map Prod.fst))
    (prior : Extends s.2.2 (image before)) (host : Compatible image dir before t phase) :
    Change s (advance image before s phase) ∧
      Extends (advance image before s phase).2.2 (image (before ++ t)) := by
  cases effect with
  | idle => exact ⟨.quiet,prior.trans host⟩
  | @halted p reads ops kept _ _ pre _ _ _ _ _ _ tried _ seg _ _ _ _ =>
    obtain ⟨grow,stable,honors,last⟩ := host
    have fresh := (tried.2.2.2.1.2 _ stable (Fresh.empty _)).1
    have perm : (Renames.ordered p.batch).Perm p.batch := List.mergeSort_perm _ _
    have unique := (perm.symm.map Prod.fst).nodup fresh.unique
    have exactImage := honors.exact_image (unique.sublist (seg.1.sublist.map Prod.fst))
    have sub : kept ⊆ p.batch := fun _ h => perm.mem_iff.mp (seg.1.subset h)
    have more := (prior.trans grow).trans (exactImage.symm ▸ fresh.preserves sub :
      Extends (image (before ++ reads)) (image (before ++ reads ++ ops)))
    rw [advance]
    split
    · exact ⟨.flushed more,last⟩
    · exact ⟨.quiet,more.trans last⟩
  | published tried _ _ _ _ _ _ post =>
    obtain ⟨grow,stable,honors,limit,last⟩ := host
    obtain ⟨rfl,_,_,_,_,_,_,written⟩ := tried
    refine ⟨.published (prior.trans grow) read written (post image _ stable honors limit).1 _,?_⟩
    simp only [advance,replaced]
    split <;> exact last

end Tig.Power
