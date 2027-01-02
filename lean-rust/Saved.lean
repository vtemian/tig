import Prefetch

namespace Tig.Probe
open Numbered

-- A failed reservation can also be a failed read. Preserve the exact
-- file trace in all three cases, with no stable file map assumption.
def Refused (dir : UInt32) (batch : Batch) (raw : Bytes) (t : Trace) (e : String) :=
  let key := address raw
  Probed dir batch key t (.error e) ∨
    ∃ prior, Probed dir batch key t (.ok (some prior)) ∧
      ((address prior ≠ key ∧ e = "object digest mismatch") ∨
       (address prior = key ∧ prior ≠ raw ∧ e = "object collision"))

theorem refused {dir batch raw t e}
    (h : Script.Runs ((stage batch raw).run dir) t (.error e)) :
    Refused dir batch raw t e := by
  obtain ⟨seen,got,same⟩ := reserved h
  cases seen with
  | error => cases same; exact .inl got
  | ok prior =>
    cases prior with
    | none => contradiction
    | some old =>
      refine .inr ⟨old,got,?_⟩
      change Except.error e = reservation batch raw (some old) at same
      rw [reservation,reuse] at same
      split at same
      · next wrong => cases same; exact .inl ⟨wrong,rfl⟩
      · next digest =>
        split at same
        · contradiction
        · next collision => cases same; exact .inr ⟨Classical.byContradiction digest,collision,rfl⟩

-- A failed patch preserves all earlier attempts including reuses.
-- It stops at a put, never at a deletion.
def FailedBlob (dir : UInt32) (batch : Batch) (edits : Patch) (t : Trace) (e : String) :=
  ∃ path data before rest xs pending last,
    edits = before ++ (path,some data)::rest ∧
    Trial.Series dir batch xs pending ∧ xs.map Trial.raw = Trial.blobs before ∧
    t = xs.flatMap Trial.calls ++ last ∧ Refused dir pending (tagged "blob" data) last e

theorem failed_blob {dir batch edits t e}
    (h : Script.Runs ((stagePatch batch edits).run dir) t (.error e)) :
    FailedBlob dir batch edits t e := by
  induction edits generalizing batch t with
  | nil => cases h
  | cons pair edits ih =>
    rcases pair with ⟨path,_ | data⟩
    · rw [stagePatch] at h
      rcases split_any h with ⟨_,eq,bad⟩ | ⟨⟨_,_⟩,_,_,_,_,done⟩
      · cases eq
        obtain ⟨key,raw,before,rest,xs,b,last,rfl,series,keys,trace,failure⟩ := ih bad
        exact ⟨key,raw,(path,none)::before,rest,xs,b,last,rfl,series,keys,trace,failure⟩
      · cases done
    · rw [stagePatch] at h
      rcases split_any h with ⟨_,eq,bad⟩ | ⟨⟨key,next⟩,left,_,rfl,step,tail⟩
      · cases eq
        exact ⟨path,data,[],edits,[],batch,t,rfl,.nil _,rfl,rfl,refused bad⟩
      rcases split_any tail with ⟨_,eq,bad⟩ | ⟨⟨_,_⟩,_,_,_,_,done⟩
      · cases eq
        obtain ⟨k,raw,before,rest,xs,b,last,rfl,series,keys,trace,failure⟩ := ih bad
        let x : Trial := ⟨batch,tagged "blob" data,key,left,next⟩
        have ran : Trial.Ran dir x := step
        exact ⟨k,raw,(path,some data)::before,rest,x::xs,b,last,rfl,.cons ran series,
          by rw [List.map_cons,keys]; rfl,by simp [trace,x],failure⟩
      · cases done

-- Follow the exact overlay and tree through all changed buckets.
-- Removing the last path in a slot does not stage a bucket.
inductive Saved (dir : UInt32) :
    Entries → Batch → Dirty → Trace → Entries → Batch → Prop where
  | nil (tree b) : Saved dir tree b [] [] tree b
  | erase {tree b tag rest calls final last} :
      Saved dir (setPath tree tag none) b rest calls final last →
      Saved dir tree b ((tag,[])::rest) calls final last
  | put {tree b tag items rest checks calls tail key next final last} :
      items ≠ [] → Children dir b blobs items checks none →
      Trial.Ran dir ⟨b,bucket items,key,calls,next⟩ →
      Saved dir (setPath tree tag (some key)) next rest tail final last →
      Saved dir tree b ((tag,items)::rest) (checks ++ (calls ++ tail)) final last

def Broken (dir : UInt32) (b : Batch) (items : Entries) (t : Trace) (e : String) :=
  items ≠ [] ∧ (Children dir b blobs items t (some e) ∨
    ∃ checks last, t = checks ++ last ∧ Children dir b blobs items checks none ∧
      Refused dir b (bucket items) last e)

def FailedBucket (dir : UInt32) (tree : Entries) (b : Batch) (dirty : Dirty) (t : Trace) (e : String) :=
  ∃ tag items before rest cache pending earlier last,
    dirty = before ++ (tag,items)::rest ∧ t = earlier ++ last ∧
    Saved dir tree b before earlier cache pending ∧ Broken dir pending items last e

attribute [local instance] probeLaws

theorem Saved.cons {dir tree b tag items first cache next rest tail final last}
    (step : Script.Runs ((saveBucket (tree,b) (tag,items)).run dir) first (.ok (cache,next)))
    (more : Saved dir cache next rest tail final last) :
    Saved dir tree b ((tag,items)::rest) (first ++ tail) final last := by
  simp only [saveBucket,pure_bind] at step
  split at step
  · next empty =>
    cases step
    simp at empty
    subst items
    exact .erase more
  · next ne =>
    obtain ⟨_,_,_,rfl,read,step⟩ := split_run step
    obtain ⟨⟨key,after⟩,_,_,rfl,run,done⟩ := split_run step
    cases done
    rw [List.append_nil,List.append_assoc]
    exact .put (by simpa using ne) (check_blobs read) run more

theorem saved {dir tree b dirty t final last}
    (h : Script.Runs ((List.foldlM saveBucket (tree,b) dirty).run dir) t (.ok (final,last))) :
    Saved dir tree b dirty t final last := by
  induction dirty generalizing tree b t with
  | nil => cases h; exact .nil _ _
  | cons pair rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨⟨_,_⟩,_,_,rfl,step,tail⟩ := split_run h
    exact .cons step (ih tail)

theorem broken {dir tree b tag items t e}
    (h : Script.Runs ((saveBucket (tree,b) (tag,items)).run dir) t (.error e)) :
    Broken dir b items t e := by
  simp only [saveBucket,pure_bind] at h
  split at h
  · cases h
  · next ne =>
    refine ⟨by simpa using ne,?_⟩
    rcases split_any h with ⟨_,eq,bad⟩ | ⟨_,left,right,rfl,read,tail⟩
    · cases eq; exact .inl (check_blobs bad)
    rcases split_any tail with ⟨_,eq,bad⟩ | ⟨⟨_,_⟩,_,_,_,_,done⟩
    · cases eq; exact .inr ⟨left,right,rfl,check_blobs read,refused bad⟩
    · cases done

theorem failed_bucket {dir tree b dirty t e}
    (h : Script.Runs ((List.foldlM saveBucket (tree,b) dirty).run dir) t (.error e)) :
    FailedBucket dir tree b dirty t e := by
  induction dirty generalizing tree b t with
  | nil => cases h
  | cons pair rest ih =>
    rw [List.foldlM_cons] at h
    rcases split_any h with ⟨_,eq,bad⟩ | ⟨⟨_,_⟩,left,_,rfl,step,tail⟩
    · cases eq
      exact ⟨pair.1,pair.2,[],rest,tree,b,[],t,rfl,rfl,.nil _ _,broken bad⟩
    · obtain ⟨tag,items,pre,more,cache,pending,calls,last,rfl,rfl,prior,bad⟩ := ih tail
      exact ⟨tag,items,pair::pre,more,cache,pending,left ++ calls,last,rfl,
        (List.append_assoc ..).symm,.cons step prior,bad⟩

-- The same candidate projection used by authorization also applies
-- to the exact successful prefix of a failed submission.
theorem Saved.attempts {dir tree b dirty t final last}
    (h : Saved dir tree b dirty t final last) :
    Trial.Inside dir b t last (Trial.buckets dirty) := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl,by simp⟩
  | erase _ ih => exact ih
  | @put tree b tag items rest checks calls tail key next final last ne _ run _ ih =>
    have step := (Trial.single (dir := dir) (before := b) (raw := bucket items)
      (k := key) (t := calls) (after := next) run).2
    simpa [Trial.buckets,ne] using (step.join ih).grow checks []

theorem failed_prefix {dir tree b dirty t e}
    (h : Script.Runs ((List.foldlM saveBucket (tree,b) dirty).run dir) t (.error e))
    (a : Dictionary) (seed : a.Seeded) :
    ∃ tag items before rest pending earlier last xs, ∃ d : Dictionary,
      dirty = before ++ (tag,items)::rest ∧ t = earlier ++ last ∧
      Trial.Series dir b xs pending ∧ xs.map Trial.raw = Trial.buckets before ∧
      (xs.flatMap Trial.calls).Sublist earlier ∧ Broken dir pending items last e ∧
      a.Keeps d ∧ ∀ c, d.Keeps c →
        xs.map (fun x => some (d.code x.key)) =
          (Trial.buckets before).map (fun raw => c.lookup (utf8 (address raw))) ∧
        xs.map (Trial.decision c) = xs.map (fun x => if x.reused then 1 else 2) := by
  obtain ⟨tag,items,before,rest,_,pending,earlier,last,rfl,rfl,good,bad⟩ := failed_bucket h
  obtain ⟨xs,d,series,sub,same,_,keep,later⟩ := good.attempts.numbered a seed
  exact ⟨tag,items,before,rest,pending,earlier,last,xs,d,rfl,rfl,series,same,sub,bad,keep,later⟩

end Tig.Probe
