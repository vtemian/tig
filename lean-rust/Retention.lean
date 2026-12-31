import Placement

namespace Tig

private theorem fetched {f b id bytes} (ok : Probe.inspect f (fetch b id) = .ok bytes) :
    overlay f b id = some bytes := by
  obtain ⟨prior,h,done⟩ := Probe.sequence ok
  cases prior with
  | none => contradiction
  | some value =>
    cases done
    unfold probeFile at h
    split at h
    · contradiction
    · apply Except.ok.inj (ε := String)
      unfold overlay
      cases e : b.lookup id <;> rw [e] at h
      · exact (Probe.inspect_get f id).symm.trans h
      · exact h

private def Cached (f : Probe.Files) (b inputs : Batch) :=
  ∀ kv ∈ inputs, overlay f b kv.1 = some kv.2

private theorem cache_step {f tree b inputs change after}
    (prior : Cached f b inputs)
    (ok : Probe.inspect f (prefetch tree b inputs change) = .ok after) :
    Cached f b after := by
  unfold prefetch at ok
  split at ok
  · split at ok
    · cases ok; exact prior
    · obtain ⟨_,_,tail⟩ := Probe.sequence ok
      obtain ⟨_,read,done⟩ := Probe.sequence tail
      cases done
      intro kv mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact fetched read
      · exact prior kv old
  · cases ok; exact prior

private theorem cached {f tree b inputs changes after}
    (prior : Cached f b inputs)
    (ok : Probe.inspect f (List.foldlM (prefetch tree b) inputs changes) = .ok after) :
    Cached f b after := by
  induction changes generalizing inputs with
  | nil => cases ok; exact prior
  | cons _ xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,first,rest⟩ := Probe.sequence ok
    exact ih (cache_step prior first) rest

-- Unlike Located this includes the decoder's actual result in the parent.
def OriginalAt (f : Probe.Files) (tree : Entries) (path : String) (id : Option String) :=
  (tree.lookup (slot path) = none ∧ id = none) ∨
    ∃ b items, tree.lookup (slot path) = some b ∧ Backed f [] b (bucket items) ∧
      readBucket (bucket items) (slot path) = .ok items ∧ items.lookup path = id

theorem OriginalAt.located {f tree path id} (atPath : OriginalAt f tree path id) :
    Located f tree path id := by
  rcases atPath with absent | ⟨b,items,edge,obj,_,hit⟩
  · exact .inl absent
  · refine .inr ⟨b,items,edge,obj,?_⟩
    cases id with
    | some => exact lookup_member hit
    | none => exact fun pair mem => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hit pair mem)

private theorem parent_lookup {f batch tree inputs path id items}
    (prior : OriginalAt f tree path id) (fresh : Fresh f batch) (cache : Cached f batch inputs)
    (ok : original tree inputs (slot path) = .ok items) : items.lookup path = id := by
  unfold original at ok
  rcases prior with ⟨blank,rfl⟩ | ⟨b,old,edge,obj,decode,hit⟩
  · rw [blank] at ok; cases ok; rfl
  · rw [edge] at ok
    cases read : inputs.lookup b with
    | none => simp [read] at ok
    | some data =>
      have same : data = bucket old := Option.some.inj
        ((cache _ (lookup_member read)).symm.trans (keep_old fresh (disk_only obj) (.refl _)))
      subst data
      simp [read,verified,obj.2.1,Bind.bind,Except.bind,decode] at ok
      exact ok ▸ hit

-- Includes a missing key in a populated slot, an absent slot and a key
-- that shares its bucket with one or more changed or deleted siblings.
theorem edit_retains {f v name expected incoming g batch changes p path id s}
    (fresh : Fresh f batch) (parent : TreeBacked f expected)
    (ok : Probe.inspect f (View.edit v name expected incoming g batch changes) = .ok p)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch))
    (root : Authenticated f expected s) (prior : OriginalAt f s.tree path id)
    (untouched : path ∉ changes.map Prod.fst) :
    Located (overlay f p.batch) p.target.tree path id := by
  apply edit_from_slots fresh parent ok inj limit
  intro old inputs dirty read pre rebuilt
  unfold View.root at read
  split at read <;> try contradiction
  have eq := root.same (snapshot_auth read)
  subst old
  have cache := cached (by intro kv mem; contradiction) pre
  exact ⟨rebuilt_retains untouched (fun _ => parent_lookup prior fresh cache) rebuilt,
    fun _ => prior.located.move (fresh.preserves (.refl _)) rfl⟩

end Tig
