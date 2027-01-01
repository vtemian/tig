import Planning
import Witness

namespace Tig.Planning
open Probe Numbered Numbered.Dictionary

variable {dir : UInt32} {b pending : Batch} {t : Trace} {key : String}

def names (xs : List Bytes) := xs.map fun raw => utf8 (address raw)

-- Track every attempted insertion in order, even a reuse. Only new
-- physical files enter the batch. The prefix of earlier candidates
-- can be arbitrary and the dictionary can still grow afterwards.
def Named (dir : UInt32) (b : Batch) (t : Trace) (pending : Batch)
    (ms : List Permit.Layout) (key : String) :=
  ∀ (a : Dictionary), a.Seeded → ∀ prior, ∃ d xs,
    a.Keeps d ∧ Trial.Series dir b xs pending ∧ (xs.flatMap Trial.calls).Sublist t ∧
    xs.map Trial.raw = ms.map Permit.Layout.raw ∧
    pending = (Trial.additions xs).reverse ++ b ∧
    let checked := List.zipWith (Permit.ofTrial d) xs ms
    checked.all (Permit.permitted (d.code key)) = true ∧
    Grant.Tracks d prior (names (ms.map Permit.Layout.raw)) [] (prior ++ checked)

theorem number {ms : List Permit.Layout}
    (staged : Trial.Inside dir b t pending (ms.map Permit.Layout.raw))
    (valid : ∀ m ∈ ms, m.Valid key) : Named dir b t pending ms key := by
  intro a seed prior
  obtain ⟨xs,d,steps,part,same,batch,keep,later⟩ := staged.numbered a seed
  obtain ⟨keys,allowed⟩ := Permit.rows (seed.grow keep) steps same valid
  refine ⟨d,xs,keep,steps,part,same,batch,allowed,?_⟩
  intro c grow
  have mapped := congrArg (List.map some) keys
  rw [List.map_map,List.map_map] at mapped
  rw [Grant.keys,List.map_append,List.map_nil,List.append_nil,names,List.map_map]
  exact congrArg (List.append (Grant.keys prior)) (mapped.trans (later c grow).1)

theorem initial (dir b key) : Named dir b [] b [] key :=
  number ⟨[],.nil _,rfl,by simp⟩ (by simp)

theorem blobs {xs : List Trial} (stages : Trial.Series dir b xs pending) (key) :
    Named dir b (xs.flatMap Trial.calls) pending (xs.map (Grant.blob ∘ Trial.raw)) key := by
  apply number
  · exact ⟨xs,stages,by simp [Grant.blob,Function.comp_def],List.Sublist.refl _⟩
  · intro m mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    simp [Permit.Layout.Valid,Grant.blob,shape]

theorem bucket_bytes (dirty) :
    (Permit.slots dirty).map Permit.Layout.raw = Trial.buckets dirty := by
  unfold Permit.slots Trial.buckets
  rw [List.map_filterMap]
  congr 1
  funext part
  dsimp only [Function.comp_apply]
  split <;> rfl

theorem valid_slots {dirty} (aligned : Aligned dirty) (key : String) :
    ∀ m ∈ Permit.slots dirty, m.Valid key := by
  intro m mem
  obtain ⟨p,h,done⟩ := List.mem_filterMap.mp mem
  split at done
  · contradiction
  · next ne =>
    cases done
    simp at ne
    simp only [Permit.Layout.Valid,List.length_map,List.all_eq_true,List.forall_mem_map]
    refine ⟨by simp [shape,ne],fun e he => ?_,by simp⟩
    simp [link,← slot_number,aligned p h e he]

-- There is no failed number conversion in saveBucket. Derive why
-- it is unreachable for every nonempty bucket produced by rebuild.
theorem numbered {tree inputs changes dirty} (ok : rebuild tree inputs changes = .ok dirty)
    {tag items} (mem : (tag,items) ∈ dirty) (ne : items ≠ []) :
    Slots.parse (utf8 tag) = some (slotNumber tag) := by
  obtain ⟨p,hit⟩ := List.exists_mem_of_ne_nil _ ne
  have eq : slot p.1 = tag := rebuilt_slots ok (tag,items) mem p hit
  rw [← eq, Packed.compiled_slot]
  exact (Slots.compiled _).2.trans (by rw [Packed.compiled_slot])

theorem buckets {tree dirty final} (saved : Saved dir tree b dirty t final pending)
    (aligned : Aligned dirty) (key) : Named dir b t pending (Permit.slots dirty) key := by
  apply number _ (valid_slots aligned key)
  rw [bucket_bytes]
  exact saved.attempts

theorem Candidate.named {v id other changes}
    (ok : Candidate dir v id other b changes t pending key) :
    ∃ dirty tree, Aligned dirty ∧
      let s : Snapshot := ⟨id,other,sortedByKey tree⟩
      key = address (snapshot s) ∧
      Named dir b t pending (Permit.slots dirty ++ [Grant.tip s]) key := by
  obtain ⟨_,l,_,i,dirty,_,tree,more,c,y,rfl,_,_,built,saved,_,hash,ran⟩ := ok
  have aligned := rebuilt_slots built
  refine ⟨dirty,tree,aligned,hash,?_⟩
  apply number
  · have last := (Trial.single (dir := dir) (before := more) (after := pending)
      (raw := snapshot ⟨id,other,sortedByKey tree⟩) (k := key) (t := y) ran).2
    have stages := saved.attempts.join (last.grow c [])
    rw [List.map_append,bucket_bytes]
    simpa [List.append_assoc,Grant.tip] using stages.grow (l ++ i) []
  · intro m inside
    rcases List.mem_append.mp inside with slotMem | tip
    · exact valid_slots aligned key m slotMem
    · obtain rfl := List.mem_singleton.mp tip
      simp [Grant.tip,Permit.Layout.Valid,shape,List.all_eq_true,link,hash]

theorem append_saved {tree mid final cache prior rest u}
    (past : Saved dir tree b prior t mid cache) (more : Saved dir mid cache rest u final pending) :
    Saved dir tree b (prior ++ rest) (t ++ u) final pending := by
  induction past with
  | nil => exact more
  | erase _ ih => exact .erase (ih more)
  | put ne kids run _ ih =>
    rw [List.append_assoc,List.append_assoc]
    exact .put ne kids run (ih more)

theorem bucket_step {tree mid final cache prior item u}
    (past : Saved dir tree b prior t mid cache)
    (step : Script.Runs ((saveBucket (mid,cache) item).run dir) u (.ok (final,pending)))
    (aligned : Aligned (prior ++ [item])) (key) :
    Saved dir tree b (prior ++ [item]) (t ++ u) final pending ∧ Walk dir (t ++ u) ∧
    Named dir b (t ++ u) pending (Permit.slots (prior ++ [item])) key := by
  obtain ⟨tag,items⟩ := item
  have one := Saved.cons (tag := tag) (items := items) step (Saved.nil final pending)
  rw [List.append_nil] at one
  have next := append_saved past one
  exact ⟨next,next.stage.1,buckets next aligned key⟩

theorem blob_step {xs x cache} (past : Trial.Series dir b xs cache)
    (step : Trial.Ran dir x) (same : x.before = cache) (key) :
    let ys := xs ++ [x]
    Trial.Series dir b ys x.after ∧ Walk dir (ys.flatMap Trial.calls) ∧
      Named dir b (ys.flatMap Trial.calls) x.after (ys.map (Grant.blob ∘ Trial.raw)) key := by
  subst cache
  have next := past.join (.cons step (.nil _))
  exact ⟨next,(series next).1,blobs next key⟩

end Tig.Planning
