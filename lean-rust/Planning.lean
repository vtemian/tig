import TraceFailure
import Production

namespace Tig.Planning
open Probe Numbered TraceFailure

variable {dir : UInt32} {b : Batch} {v : View} {name id other e : String}
  {changes : Changes} {t : Trace} {raw : Bytes} {g : Option String} {out : Result Proposal}

theorem refused (bad : Refused dir b raw t e) : Walk dir t ∧ Normal e := by
  rcases bad with fail | ⟨_,read,⟨_,rfl⟩ | ⟨_,_,rfl⟩⟩
  · exact ⟨fail.walk,probed fail⟩
  · exact ⟨read.walk,normal rfl⟩
  · exact ⟨read.walk,normal rfl⟩

theorem failed_blob {edits} (bad : FailedBlob dir b edits t e) : Walk dir t ∧ Normal e := by
  obtain ⟨_,_,_,_,_,_,_,_,steps,_,rfl,last⟩ := bad
  exact ⟨(series steps).1.join (refused last).1,(refused last).2⟩

theorem failed_bucket {tree dirty} (bad : FailedBucket dir tree b dirty t e) :
    Walk dir t ∧ Normal e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,saved,_,fail⟩ := bad
  rcases fail with kids | ⟨_,_,rfl,kids,last⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,lost⟩ := kids.first_failure
    exact ⟨saved.stage.1.join kids.walk,blob lost⟩
  · exact ⟨saved.stage.1.join (kids.walk.join (refused last).1),(refused last).2⟩

theorem failed_input {tree} (bad : FailedInput dir b tree [] changes t e) :
    Walk dir t ∧ Normal e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,prior,_,_,fail⟩ := bad
  refine ⟨prior.walk.join ?_,TraceFailure.fetched fail⟩
  rcases fail with lost | ⟨miss,_⟩
  · exact lost.walk
  · exact miss.walk

def FailedSubmission (dir : UInt32) (id other : String) (b : Batch) (tree : Entries)
    (dirty : Dirty) (t : Trace) (e : String) :=
  FailedBucket dir tree b dirty t e ∨
  ∃ updated more staged rest, t = staged ++ rest ∧ Saved dir tree b dirty staged updated more ∧
    (Children dir more buckets (sortedByKey updated) rest (some e) ∨
    ∃ checks tail, rest = checks ++ tail ∧
      Children dir more buckets (sortedByKey updated) checks none ∧
      Refused dir more (snapshot ⟨id,other,sortedByKey updated⟩) tail e)

theorem submission {tree dirty} (bad : FailedSubmission dir id other b tree dirty t e) :
    Walk dir t ∧ Normal e := by
  rcases bad with fail | ⟨_,_,_,_,rfl,saved,fail⟩
  · exact failed_bucket fail
  rcases fail with kids | ⟨_,_,rfl,kids,last⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,lost⟩ := kids.first_failure
    exact ⟨saved.stage.1.join kids.walk,TraceFailure.bucket lost⟩
  · exact ⟨saved.stage.1.join (kids.walk.join (refused last).1),(refused last).2⟩

def FailedPreparation (dir : UInt32) (v : View) (id other : String) (b : Batch)
    (changes : Changes) (t : Trace) (e : String) :=
  Lookup.Root dir [] v.log id t (.error e) ∨
  ∃ s loaded rest, t = loaded ++ rest ∧ Lookup.Root dir [] v.log id loaded (.ok s) ∧
    (FailedInput dir b s.tree [] changes rest e ∨
    ∃ cache inputs tail, rest = inputs ++ tail ∧ Prefetched dir b s.tree [] changes inputs cache ∧
      ((rebuild s.tree cache changes = .error e ∧ tail = []) ∨
       ∃ dirty, rebuild s.tree cache changes = .ok dirty ∧
         FailedSubmission dir id other b s.tree dirty tail e))

theorem preparation (bad : FailedPreparation dir v id other b changes t e) :
    Walk dir t ∧ Normal e := by
  rcases bad with root | ⟨_,_,_,rfl,root,fail⟩
  · exact ⟨root.walk,TraceFailure.root root⟩
  rcases fail with lost | ⟨_,_,_,rfl,cache,fail⟩
  · exact ⟨root.walk.join (failed_input lost).1,(failed_input lost).2⟩
  rcases fail with ⟨error,rfl⟩ | ⟨_,_,bad⟩
  · exact ⟨root.walk.join (cache.walk.join .still),normal (Ordinary.rebuildErrors _ _ _ _ error)⟩
  · exact ⟨root.walk.join (cache.walk.join (submission bad).1),(submission bad).2⟩

-- Ends immediately after staging the new snapshot, before testing
-- the required ID or inspecting the target for authorization.
def Candidate (dir : UInt32) (v : View) (id other : String) (b : Batch)
    (changes : Changes) (t : Trace) (pending : Batch) (key : String) :=
  ∃ s loaded cache inputs dirty staged tree more checks calls,
    t = loaded ++ (inputs ++ (staged ++ (checks ++ calls))) ∧
    Lookup.Root dir [] v.log id loaded (.ok s) ∧
    Prefetched dir b s.tree [] changes inputs cache ∧
    rebuild s.tree cache changes = .ok dirty ∧
    Saved dir s.tree b dirty staged tree more ∧
    Children dir more buckets (sortedByKey tree) checks none ∧
    key = address (snapshot ⟨id,other,sortedByKey tree⟩) ∧
    Trial.Ran dir ⟨more,snapshot ⟨id,other,sortedByKey tree⟩,key,calls,pending⟩

theorem Candidate.produced {pending key} (ok : Candidate dir v id other b changes t pending key) :
    ∃ tree, Probe.Produced dir t b pending key (snapshot ⟨id,other,sortedByKey tree⟩) := by
  obtain ⟨_,_,_,_,_,_,tree,_,_,_,rfl,root,inputs,_,saved,checked,_,ran⟩ := ok
  exact ⟨tree,(Stage.unchanged root.walk).prepare ((Stage.unchanged inputs.walk).prepare
    (saved.stage.prepare ((Stage.unchanged checked.walk).prepare (propose ran))))⟩

theorem Candidate.walk {pending key} (ok : Candidate dir v id other b changes t pending key) :
    Walk dir t := by obtain ⟨_,produced⟩ := ok.produced; exact produced.1.1

theorem split_edit (h : EditTrace dir v name id other g b changes t out) :
    (∃ e, out = .error e ∧ FailedPreparation dir v id other b changes t e) ∨
    ∃ pre last pending key, t = pre ++ last ∧ Candidate dir v id other b changes pre pending key ∧
      Guarded dir v name id g pending key last out := by
  rcases h with ⟨miss,rfl,rfl⟩ | ⟨seen,⟨_,rfl,bad⟩ | ⟨s,l,_,rfl,read,rest⟩⟩
  · exact .inl ⟨_,rfl,.inl (.absent miss)⟩
  · exact .inl ⟨_,rfl,.inl (.read seen bad)⟩
  have root : Lookup.Root dir [] v.log id l (.ok s) := .read seen read
  rcases rest with ⟨_,rfl,bad⟩ | ⟨cache,i,_,rfl,inputs,tail⟩
  · exact .inl ⟨_,rfl,.inr ⟨_,_,_,rfl,root,.inl bad⟩⟩
  rcases tail with ⟨_,bad,rfl,rfl⟩ | ⟨dirty,rebuilt,tail⟩
  · exact .inl ⟨_,rfl,.inr ⟨_,_,_,rfl,root,.inr ⟨_,_,_,rfl,inputs,.inl ⟨bad,rfl⟩⟩⟩⟩
  rcases tail with ⟨_,rfl,bad⟩ | ⟨tree,more,x,_,rfl,saved,body⟩
  · exact .inl ⟨_,rfl,.inr ⟨_,_,_,rfl,root,.inr ⟨_,_,_,rfl,inputs,.inr ⟨_,rebuilt,.inl bad⟩⟩⟩⟩
  rcases body with ⟨_,rfl,bad⟩ | ⟨c,_,rfl,checks,tail⟩
  · exact .inl ⟨_,rfl,.inr ⟨_,_,_,rfl,root,.inr ⟨_,_,_,rfl,inputs,.inr ⟨_,rebuilt,
      .inr ⟨_,_,_,_,rfl,saved,.inl bad⟩⟩⟩⟩⟩
  rcases tail with ⟨_,rfl,bad⟩ | ⟨pending,y,last,rfl,ran,guarded⟩
  · exact .inl ⟨_,rfl,.inr ⟨_,_,_,rfl,root,.inr ⟨_,_,_,rfl,inputs,.inr ⟨_,rebuilt,
      .inr ⟨_,_,_,_,rfl,saved,.inr ⟨_,_,rfl,checks,bad⟩⟩⟩⟩⟩⟩
  exact .inr ⟨l ++ (i ++ (x ++ (c ++ y))),last,pending,_,by simp [List.append_assoc],
    ⟨s,l,cache,i,dirty,x,tree,more,c,y,rfl,root,inputs,rebuilt,saved,checks,rfl,ran⟩,guarded⟩

theorem refusal {required pending key}
    (h : Guarded dir v name id (some required) pending key t out) (wrong : required ≠ key) :
    t = [] ∧ out = .error "conflict" := by
  simpa [Guarded,wrong] using h

theorem edit (run : Script.Runs ((v.edit name id other g b changes).run dir) t out) :
    (∃ e, out = .error e ∧ FailedPreparation dir v id other b changes t e ∧
      Walk dir t ∧ Normal e) ∨
    (∃ pending key required, Candidate dir v id other b changes t pending key ∧
      g = some required ∧ required ≠ key ∧ out = .error "conflict") ∨
    ∃ pre last pending key, t = pre ++ last ∧ Candidate dir v id other b changes pre pending key ∧
      (g = none ∨ g = some key) ∧ Review dir v pending ⟨name,id,key⟩ g last out := by
  rcases split_edit (edit_trace run) with ⟨e,eq,bad⟩ | ⟨pre,last,pending,key,rfl,built,next⟩
  · exact .inl ⟨e,eq,bad,preparation bad⟩
  cases g with
  | none => exact .inr (.inr ⟨_,_,_,_,rfl,built,.inl rfl,next⟩)
  | some required =>
    by_cases same : required = key
    · subst required
      exact .inr (.inr ⟨_,_,_,_,rfl,built,.inr rfl,by simpa [Guarded] using next⟩)
    obtain ⟨rfl,eq⟩ := refusal next same
    rw [List.append_nil]
    exact .inr (.inl ⟨_,_,_,built,rfl,same,eq⟩)

end Tig.Planning
