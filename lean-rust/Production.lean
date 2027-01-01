import Walking
import Submission
import Renames

namespace Tig.Probe
open Numbered

def Stage (dir : UInt32) (t : Trace) (old new : Batch) :=
  Walk dir t ∧ ∀ f, Stable dir f t → Fresh f old →
    Fresh f new ∧ Extends (overlay f old) (overlay f new)

def Produced (dir : UInt32) (t : Trace) (old new : Batch) (key : String) (raw : Bytes) :=
  Stage dir t old new ∧ ∀ f, Stable dir f t → Fresh f old → overlay f new key = some raw

theorem Stage.unchanged {dir t b} (w : Walk dir t) : Stage dir t b b :=
  ⟨w,fun _ _ h => ⟨h,Extends.refl _⟩⟩

theorem Stage.then_stage {dir l r a b c} (x : Stage dir l a b) (y : Stage dir r b c) :
    Stage dir (l ++ r) a c := by
  refine ⟨x.1.join y.1,fun f stable fresh => ?_⟩
  obtain ⟨left,right⟩ := stable.split x.1 y.1
  obtain ⟨next,first⟩ := x.2 f left fresh
  obtain ⟨last,rest⟩ := y.2 f right next
  exact ⟨last,first.trans rest⟩

theorem Stage.prepare {dir l r a b c key raw} (x : Stage dir l a b)
    (y : Produced dir r b c key raw) : Produced dir (l ++ r) a c key raw := by
  refine ⟨x.then_stage y.1,fun f stable fresh => ?_⟩
  obtain ⟨left,right⟩ := stable.split x.1 y.1.1
  exact y.2 f right (x.2 f left fresh).1

theorem propose {dir x} (ok : Trial.Ran dir x) :
    Produced dir x.calls x.before x.after x.key x.raw := by
  refine ⟨⟨walk ok,fun _ stable fresh => ?_⟩,fun _ stable fresh => ?_⟩
  · obtain ⟨new,grow,_⟩ := stable.reserve fresh ok
    exact ⟨new,grow⟩
  · exact (stable.reserve fresh ok).2.2

theorem Prefetched.walk {dir b tree start xs calls last}
    (steps : Prefetched dir b tree start xs calls last) : Walk dir calls := by
  induction steps with
  | nil => exact .still
  | absent _ _ ih | hit _ _ _ ih => exact ih
  | read _ _ got _ ih => exact (Probed.walk got).join ih

theorem Children.walk {α dir b xs t out} {parse : String → Bytes → Result α}
    (read : Children dir b parse xs t out) : Walk dir t := by
  induction read with
  | nil => exact .still
  | step got _ ih => exact got.walk.join ih
  | failed bad => exact bad.walk

theorem series {dir a xs b} (steps : Trial.Series dir a xs b) :
    Stage dir (xs.flatMap Trial.calls) a b := by
  induction steps with
  | nil => exact .unchanged .still
  | cons first _ ih => exact (propose first).1.then_stage ih

theorem Saved.stage {dir tree b dirty t final last}
    (steps : Saved dir tree b dirty t final last) : Stage dir t b last := by
  induction steps with
  | nil => exact .unchanged .still
  | erase _ ih => exact ih
  | put _ check step _ ih =>
    exact (Stage.unchanged check.walk).then_stage ((propose step).1.then_stage ih)

-- Expose each segment of a successful edit, preserving actual trace
-- boundaries so the stable disk premise can be restricted to each read.
def Built (dir : UInt32) (v : View) (id other : String) (b : Batch) (changes : Changes)
    (t : Trace) (p : Proposal) :=
  ∃ root loaded cache inputs dirty staged tree more checks calls final,
    seen v.log id = true ∧
    t = loaded ++ (inputs ++ (staged ++ (checks ++ (calls ++ final)))) ∧
    Decoded dir [] id readSnapshot loaded (.ok root) ∧
    Prefetched dir b root.tree [] changes inputs cache ∧
    rebuild root.tree cache changes = .ok dirty ∧
    Saved dir root.tree b dirty staged tree more ∧
    Children dir more buckets (sortedByKey tree) checks none ∧
    Trial.Ran dir ⟨more,snapshot ⟨id,other,sortedByKey tree⟩,p.row.next,calls,p.batch⟩ ∧
    Decoded dir p.batch p.row.next readSnapshot final (.ok p.target)

theorem EditTrace.built {dir v name id other g b changes t p}
    (ok : EditTrace dir v name id other g b changes t (.ok p)) :
    Built dir v id other b changes t p := by
  rcases ok with ⟨_,_,bad⟩ | ⟨seen,⟨_,bad,_⟩ | ⟨root,l,_,rfl,read,rest⟩⟩ <;> try contradiction
  rcases rest with ⟨_,bad,_⟩ | ⟨cache,i,_,rfl,inputs,⟨_,_,_,bad⟩ | ⟨dirty,rebuilt,tail⟩⟩ <;>
    try contradiction
  rcases tail with ⟨_,bad,_⟩ | ⟨tree,more,s,_,rfl,saved,body⟩
  · contradiction
  rcases body with ⟨_,bad,_⟩ | ⟨c,_,rfl,checks,⟨_,bad,_⟩ | ⟨pending,x,f,rfl,ran,last⟩⟩ <;>
    try contradiction
  unfold Guarded at last
  split at last
  · obtain ⟨_,bad⟩ := last; contradiction
  rcases last with ⟨_,_,bad⟩ | ⟨_,⟨_,bad,_⟩ | ⟨target,decoded,decision⟩⟩ <;> try contradiction
  split at decision <;> try contradiction
  obtain ⟨_,eq,_,row,batch,body,_⟩ := decision
  cases eq
  refine ⟨root,l,cache,i,dirty,s,tree,more,c,x,f,seen,rfl,read,inputs,rebuilt,saved,checks,?_⟩
  rw [row,batch,body]
  exact ⟨ran,decoded⟩

theorem Built.edit {dir v id other b changes t p}
    (ok : Built dir v id other b changes t p) :
    ∃ tree pre final, t = pre ++ final ∧
      Produced dir pre b p.batch p.row.next (snapshot ⟨id,other,sortedByKey tree⟩) ∧
      Decoded dir p.batch p.row.next readSnapshot final (.ok p.target) := by
  obtain ⟨_,l,_,i,_,s,tree,_,c,x,f,_,rfl,root,inputs,_,saved,checks,ran,decoded⟩ := ok
  refine ⟨tree,l ++ (i ++ (s ++ (c ++ x))),f,by simp [List.append_assoc],?_,decoded⟩
  exact (Stage.unchanged root.walk).prepare ((Stage.unchanged inputs.walk).prepare
    (saved.stage.prepare ((Stage.unchanged checks.walk).prepare (propose ran))))

def Stored (dir : UInt32) (t : Trace) (b : Batch) (key : String) (s : Snapshot) (ops : Trace) :=
  ∀ f, Stable dir f t →
    Extends f (Renames.image f ops) ∧ Renames.image f ops = overlay f b ∧
    Authenticated (Renames.image f ops) key s

theorem stored {dir l r b key s tmp ops last} (steps : Stage dir l [] b)
    (target : Decoded dir b key readSnapshot r (.ok s))
    (done : Step.Completed dir tmp (objectSteps b) ops last) :
    Stored dir (l ++ r) b key s ops := by
  intro f stable
  obtain ⟨first,endRead⟩ := stable.split steps.1 target.walk
  have fresh := (steps.2 f first (Fresh.empty f)).1
  obtain ⟨image,grow⟩ := Renames.installed_objects fresh done
  obtain ⟨raw,got,digest,parsed⟩ := target.success
  rw [(snapshot_inverse parsed).1] at got digest parsed
  exact ⟨grow,image,by rw [image]; exact endRead.probe got,digest,parsed⟩

-- Compare the bytes, without inferring equality from the digest.
theorem submitted {dir l r b key encoded s tmp ops last} (steps : Produced dir l [] b key encoded)
    (target : Decoded dir b key readSnapshot r (.ok s))
    (done : Step.Completed dir tmp (objectSteps b) ops last) :
    Stored dir (l ++ r) b key s ops ∧
      ∀ f, Stable dir f (l ++ r) → snapshot s = encoded := by
  refine ⟨stored steps.1 target done,fun f stable => ?_⟩
  obtain ⟨first,endRead⟩ := stable.split steps.1.1 target.walk
  obtain ⟨raw,got,_,parsed⟩ := target.success
  rw [(snapshot_inverse parsed).1] at got
  exact Option.some.inj ((endRead.probe got).symm.trans (steps.2 f first (Fresh.empty f)))

end Tig.Probe
