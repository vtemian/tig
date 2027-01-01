import Candidates
import Assembly

namespace Tig.Numbered.Trial

theorem Series.join {dir b d e xs ys} (first : Series dir b xs d) (second : Series dir d ys e) :
    Series dir b (xs ++ ys) e := by
  induction first with
  | nil => exact second
  | cons head _ ih => exact .cons head (ih second)

-- The trace also contains child checks and prefetches. Keep the actual
-- ordered sublist of staging calls, including the final root attempt.
def Inside (dir : UInt32) (before : Batch) (t : Trace) (after : Batch) (raw : List Bytes) :=
  ∃ xs, Series dir before xs after ∧ xs.map Trial.raw = raw ∧ List.Sublist (xs.flatMap Trial.calls) t

theorem Inside.join {dir a b d left right xs ys}
    (first : Inside dir a left b xs) (second : Inside dir b right d ys) :
    Inside dir a (left ++ right) d (xs ++ ys) := by
  obtain ⟨l,series,rfl,earlier⟩ := first
  obtain ⟨r,later,rfl,rest⟩ := second
  exact ⟨l ++ r,series.join later,List.map_append,by rw [List.flatMap_append]; exact earlier.append rest⟩

theorem Inside.grow {dir a b t raw} (h : Inside dir a t b raw) (start stop : Trace) :
    Inside dir a (start ++ (t ++ stop)) b raw := by
  obtain ⟨xs,series,rfl,part⟩ := h
  exact ⟨xs,series,rfl,(part.trans (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _)⟩

theorem single {dir before raw t k after}
    (run : Script.Runs ((Tig.stage before raw).run dir) t (.ok (k,after))) :
    k = address raw ∧ Inside dir before t after [raw] := by
  let x : Trial := ⟨before,raw,k,t,after⟩
  have ok : Ran dir x := run
  exact ⟨(proposed ok).1,[x],.cons ok (.nil _),rfl,by simp [x]⟩

def buckets (parts : Dirty) :=
  parts.filterMap fun p => if p.2.isEmpty then none else some (bucket p.2)

theorem bucket_step {dir tree b part t next after}
    (run : Script.Runs ((saveBucket (tree,b) part).run dir) t (.ok (next,after))) :
    Inside dir b t after (buckets [part]) := by
  rcases part with ⟨tag,items⟩
  simp only [saveBucket] at run
  split at run
  · next empty =>
    cases run
    simp at empty
    exact ⟨[],.nil _,by simp [buckets,empty],by simp⟩
  · next nonempty =>
    obtain ⟨_,pre,_,rfl,_,tail⟩ := Probe.split_run run
    obtain ⟨_,checked,_,rfl,_,tail⟩ := Probe.split_run tail
    obtain ⟨⟨k,more⟩,body,_,rfl,staged,done⟩ := Probe.split_run tail
    cases done
    simp at nonempty
    simpa [buckets,nonempty,List.append_assoc] using (single staged).2.grow (pre ++ checked) []

theorem bucket_fold {dir tree b parts t next after}
    (run : Script.Runs ((List.foldlM saveBucket (tree,b) parts).run dir) t (.ok (next,after))) :
    Inside dir b t after (buckets parts) := by
  induction parts generalizing tree b t with
  | nil => cases run; exact ⟨[],.nil _,rfl,by simp⟩
  | cons part parts ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨⟨tree',b'⟩,left,right,rfl,head,tail⟩ := Probe.split_run run
    have eq : buckets (part::parts) = buckets [part] ++ buckets parts := by
      unfold buckets
      rw [← List.filterMap_append]
      rfl
    rw [eq]
    exact (bucket_step head).join (ih tail)

theorem prepared {dir v batch row g t p}
    (run : Script.Runs ((prepare v batch row g).run dir) t (.ok p)) :
    p.batch = batch ∧ p.row = row ∧ p.prior = v ∧ p.guardID = g := by
  unfold prepare at run
  split at run
  · cases run
  · obtain ⟨_,_,_,_,_,rest⟩ := Probe.split_run run
    obtain ⟨_,_,_,_,_,rest⟩ := Probe.split_run rest
    split at rest <;> cases rest
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem edit {dir v name id other guard before changes t p}
    (run : Script.Runs ((View.edit v name id other guard before changes).run dir) t (.ok p)) :
    ∃ (root : Snapshot) (inputs : Batch) (dirty : Dirty) (tree : Entries),
      rebuild root.tree inputs changes = .ok dirty ∧
      let raw := snapshot ⟨id,other,sortedByKey tree⟩
      p.row.next = address raw ∧ Inside dir before t p.batch (buckets dirty ++ [raw]) := by
  unfold View.edit at run
  obtain ⟨root,read,_,rfl,_,rest⟩ := Probe.split_run run
  obtain ⟨inputs,prefetches,_,rfl,_,rest⟩ := Probe.split_run rest
  obtain ⟨dirty,compute,_,rfl,built,rest⟩ := Probe.split_run rest
  obtain ⟨⟨tree,more⟩,fold,_,rfl,bucketsRun,rest⟩ := Probe.split_run rest
  obtain ⟨_,checks,_,rfl,_,rest⟩ := Probe.split_run rest
  obtain ⟨⟨key,all⟩,body,commit,rfl,staged,rest⟩ := Probe.split_run rest
  dsimp only at rest
  split at rest
  · cases rest
  · obtain ⟨batch,row,_,_⟩ := prepared rest
    obtain ⟨hash,last⟩ := single staged
    have clean : rebuild root.tree inputs changes = .ok dirty := by
      cases h : rebuild root.tree inputs changes <;> rw [h] at built <;> cases built
      rfl
    refine ⟨root,inputs,dirty,tree,clean,by rw [row]; exact hash,?_⟩
    rw [batch]
    have full := (bucket_fold bucketsRun).join (last.grow checks commit)
    simpa [List.append_assoc] using full.grow (read ++ prefetches ++ compute) []

-- Remove only reuses from the history to recover the exact batch
-- that the installation will sort. Deletes contributed no Trial.
def additions (xs : List Trial) : Batch :=
  xs.filterMap fun x => if x.reused then none else some (x.key,x.raw)

theorem Series.batch {dir b xs last} (series : Series dir b xs last) :
    last = (additions xs).reverse ++ b := by
  induction series with
  | nil => rfl
  | @cons x xs last ran _ ih =>
    rw [ih]
    rcases (proposed ran).2 with ⟨hit,same,_⟩ | ⟨miss,new,_⟩
    · simp [additions,hit,same]
    · simp [additions,miss,new]

theorem Inside.numbered {dir before t after raw} (staged : Inside dir before t after raw)
    (a : Dictionary) (seed : a.Seeded) :
    ∃ (xs : List Trial) (b : Dictionary), Series dir before xs after ∧
      List.Sublist (xs.flatMap Trial.calls) t ∧ xs.map Trial.raw = raw ∧
      after = (additions xs).reverse ++ before ∧ a.Keeps b ∧
      ∀ c, b.Keeps c →
        xs.map (fun x => some (b.code x.key)) = raw.map (fun bytes => c.lookup (utf8 (address bytes))) ∧
        xs.map (decision c) = xs.map (fun x => if x.reused then 1 else 2) := by
  obtain ⟨xs,series,rfl,part⟩ := staged
  obtain ⟨keep,stable⟩ := tagged seed series.all
  refine ⟨xs,_,series,part,rfl,series.batch,keep,fun c more => ⟨?_,(stable c more).2⟩⟩
  rw [(stable c more).1,List.map_map]
  apply List.map_congr_left
  intro x mem
  simp only [Function.comp_apply,(proposed (series.all x mem)).1]

theorem patch {dir v name id parse t p}
    (run : Script.Runs ((View.patch v name id parse).run dir) t (.ok p)) :
    ∃ (edits : Patch) (dirty : Dirty) (tree : Entries),
      parse () = .ok edits ∧ Aligned dirty ∧
      let raw := snapshot ⟨id,"",sortedByKey tree⟩
      p.row.next = address raw ∧
      Inside dir [] t p.batch (blobs edits ++ (buckets dirty ++ [raw])) := by
  unfold View.patch at run
  obtain ⟨_,first,_,rfl,_,tail⟩ := Probe.split_run run
  obtain ⟨edits,reading,_,rfl,parsed,tail⟩ := Probe.split_run tail
  obtain ⟨⟨changes,b⟩,prefixCalls,_,rfl,steps,tail⟩ := Probe.split_run tail
  obtain ⟨_,xs,series,keys,trace⟩ := staged steps
  obtain ⟨_,_,dirty,tree,built,hash,more⟩ := edit tail
  have written : Inside dir [] prefixCalls b (blobs edits) :=
    ⟨xs,series,keys,trace.symm ▸ List.Sublist.refl _⟩
  have ok : parse () = .ok edits := by
    cases h : parse () <;> rw [h] at parsed <;> cases parsed
    rfl
  refine ⟨edits,dirty,tree,ok,rebuilt_slots built,hash,?_⟩
  simpa [List.append_assoc] using (written.join more).grow (first ++ reading) []

theorem merge {dir v name id incoming g t p}
    (run : Script.Runs ((View.mergeInto v name id incoming g).run dir) t (.ok p)) :
    ∃ (dirty : Dirty) (tree : Entries), Aligned dirty ∧
      let raw := snapshot ⟨id,incoming,sortedByKey tree⟩
      p.row.next = address raw ∧ Inside dir [] t p.batch (buckets dirty ++ [raw]) := by
  unfold View.mergeInto at run
  obtain ⟨_,a,_,rfl,_,tail⟩ := Probe.split_run run
  split at tail
  · cases tail
  · obtain ⟨_,b,_,rfl,_,tail⟩ := Probe.split_run tail
    obtain ⟨_,c,_,rfl,_,tail⟩ := Probe.split_run tail
    obtain ⟨_,d,_,rfl,_,tail⟩ := Probe.split_run tail
    obtain ⟨_,e,_,rfl,_,tail⟩ := Probe.split_run tail
    obtain ⟨_,f,_,rfl,_,tail⟩ := Probe.split_run tail
    obtain ⟨_,h,_,rfl,_,tail⟩ := Probe.split_run tail
    obtain ⟨_,_,dirty,tree,built,hash,more⟩ := edit tail
    refine ⟨dirty,tree,rebuilt_slots built,hash,?_⟩
    simpa [List.append_assoc] using more.grow (a ++ b ++ c ++ d ++ e ++ f ++ h) []

theorem genesis {dir t p} (run : Script.Runs (Tig.init.run dir) t (.ok p)) :
    p.row.next = address (snapshot {}) ∧ Inside dir [] t p.batch [snapshot {}] := by
  unfold Tig.init at run
  obtain ⟨⟨key,b⟩,first,last,rfl,step,tail⟩ := Probe.split_run run
  obtain ⟨batch,row,_,_⟩ := prepared tail
  obtain ⟨hash,more⟩ := single step
  rw [row,batch]
  exact ⟨hash,by simpa using more.grow [] last⟩

theorem branch {dir v name id t p} (run : Script.Runs ((fork v name id).run dir) t (.ok p)) :
    p.row.next = id ∧ p.batch = [] ∧ Inside dir [] t p.batch [] := by
  obtain ⟨batch,row,_,_⟩ := prepared run
  rw [row,batch]
  exact ⟨rfl,rfl,[],.nil _,rfl,List.nil_sublist t⟩

end Tig.Numbered.Trial
