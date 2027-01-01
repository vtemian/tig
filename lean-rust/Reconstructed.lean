import Layers

namespace Tig.Numbered.Dictionary

-- The old files determine availability. The codec can instead use any
-- later image that preserves immutable objects under their original names.
def available (a : Dictionary) (f : Probe.Files) (i : Nat) :=
  match a.fetch f i with
  | none => false
  | some raw => a.names[i]? == some (utf8 (address raw))

def codec (a : Dictionary) (g : Probe.Files) : Graph.Codec where
  digest i := ((a.fetch g i).bind fun raw => a.lookup (utf8 (address raw))).getD 0
  info := a.info g

theorem Source.realize {a : Dictionary} {f g id raw} (src : a.Source f id raw)
    (grow : Extends f g) :
    a.code id ≠ 0 ∧ a.available f (a.code id) = true ∧
      (a.codec g).digest (a.code id) = a.code id := by
  have before := src.read (b := a) (fun _ _ h => h) (Extends.refl f)
  have after := src.read (b := a) (fun _ _ h => h) grow
  refine ⟨Nat.ne_of_gt before.1,?_,?_⟩
  · simp [available,before.2.2.2,src.2.1,src.1.assigned.2.1]
  · simp [codec,after.2.2.2,after.2.2.1]

theorem Source.object {a : Dictionary} {f g id raw db} (src : a.Source f id raw)
    (grow : Extends f g) (links : a.validLinks g (a.code id) = true)
    (bound : ∀ x ∈ (a.info g (a.code id)).children, db x.2 = x.2 ∧ x.2 ≠ 0) :
    Graph.Object (a.codec g) db (a.code id) (a.code id) := by
  obtain ⟨nz,_,digest⟩ := src.realize grow
  simp only [validLinks,List.length_map,Bool.and_eq_true,List.all_eq_true,List.forall_mem_map] at links
  refine ⟨nz,digest.symm,by simpa only [Graph.kind,if_neg nz,codec] using links.1,?_⟩
  intro x mem
  obtain ⟨eq,pos⟩ := bound x mem
  exact ⟨by rwa [eq],by
    simpa only [Graph.read,Graph.kind,eq,if_neg nz,if_neg pos,codec,edge] using links.2 x mem⟩

theorem Leaf.indexed {a : Dictionary} {f g id} (leaf : a.Leaf f id) (grow : Extends f g) :
    Layers.blobs (a.available f) (a.codec g) (a.code id) = a.code id ∧ a.code id ≠ 0 := by
  have file := leaf
  obtain ⟨_,src⟩ := file
  obtain ⟨nz,has,_⟩ := src.realize grow
  refine ⟨Layers.included (Layers.blank _ (a.codec g)).1 has ?_ (src.object grow (leaf.valid grow) ?_),nz⟩
  · simp [Graph.kind,nz,codec,leaf.info grow]
  · simp [leaf.info grow]

theorem Branch.indexed {a : Dictionary} {f g e} (branch : a.Branch f e) (grow : Extends f g) :
    Layers.parts (a.available f) (a.codec g) (a.code e.2) = a.code e.2 ∧ a.code e.2 ≠ 0 := by
  have file := branch
  obtain ⟨_,src,_⟩ := file
  obtain ⟨nz,has,_⟩ := src.realize grow
  obtain ⟨items,_,decoded,all⟩ := branch.info grow
  refine ⟨Layers.included (Layers.blob_index _ _).1 has ?_
    (src.object grow (branch.valid grow).1 ?_),nz⟩
  · simp [Graph.kind,nz,codec,decoded]
  · rw [decoded]
    simp only [children,List.forall_mem_map]
    exact fun p hp => (all p hp).2.indexed grow

theorem Root.indexed {a : Dictionary} {f g id} (root : a.Root f id) (grow : Extends f g) :
    Graph.kind (a.codec g) (a.code id) = 3 ∧ a.available f (a.code id) = true ∧
    Graph.Object (a.codec g) (Layers.parts (a.available f) (a.codec g)) (a.code id) (a.code id) := by
  have file := root
  obtain ⟨_,src,_⟩ := file
  obtain ⟨nz,has,_⟩ := src.realize grow
  obtain ⟨s,decoded,all⟩ := root.info grow
  refine ⟨?_,has,src.object grow (root.valid grow).1 ?_⟩
  · simp [Graph.kind,nz,codec,decoded,snapshotInfo]
  · rw [decoded]
    simp only [snapshotInfo,children,List.forall_mem_map]
    exact fun p hp => (all p hp).indexed grow

theorem next_codes {a : Dictionary} (seed : a.Seeded) (bs : List BoundRow) :
    (entries (a.index seed) bs).map Entry.next = (history bs).map (fun e => a.code e.next) := by
  induction bs with
  | nil => rfl
  | cons p ps ih =>
    rw [entries,List.map_cons,ih]
    rfl

theorem reconstructed {f bytes} (ok : Probe.inspect f recoverPlan = .ok (.answer bytes))
    (a : Dictionary) (seed : a.Seeded) :
    ∃ (v : View) (d : Dictionary) (good : d.Seeded),
      OnDisk f v ∧ bytes = jsonObject v.refs ∧ a.Keeps d ∧ d.Covers v.rows.reverse ∧
      let rs := entries (d.index good) v.rows.reverse
      audit rs = true ∧ ∀ g, Extends f g →
        let c := d.codec g
        let db := Layers.index (d.available f) c rs
        Layers.Valid (d.available f) c db ∧
        (∀ i, db i ≠ 0 → Graph.check c db i (db i) = 1) ∧
        ∀ i, Graph.kind c (db i) = 3 ↔ ∃ e ∈ v.log, d.code e.next = i := by
  obtain ⟨v,d,good,disk,rfl,old,cover,audit,all⟩ := recovered_graph ok a seed
  refine ⟨v,d,good,disk,rfl,old,cover,audit,fun g grow => ?_⟩
  let rs := entries (d.index good) v.rows.reverse
  have targets (i) : (∃ e ∈ rs, e.next = i) ↔ ∃ e ∈ v.log, d.code e.next = i := by
    change (∃ e ∈ rs, Entry.next e = i) ↔ ∃ e ∈ history v.rows.reverse, d.code e.next = i
    unfold rs
    rw [← List.mem_map,next_codes good,List.mem_map]
  have ready (i) (hit : Layers.occurs i rs = true) :
      Graph.kind (d.codec g) i = 3 ∧ d.available f i = true ∧
      Graph.Object (d.codec g) (Layers.parts (d.available f) (d.codec g)) i i := by
    obtain ⟨e,mem,rfl⟩ := (targets i).mp (by
      obtain ⟨x,h,eq⟩ := List.any_eq_true.mp hit
      exact ⟨x,h,(beq_iff_eq.mp eq).symm⟩)
    have seen : Tig.seen v.log e.next = true := List.any_eq_true.mpr ⟨e,mem,beq_self_eq_true _⟩
    exact ((all d (fun _ _ h => h)).2 _ ((published_iff d good v _).mpr seen)).indexed grow
  have valid := Layers.indexed (rs := rs) (fun i h => (ready i h).2)
  exact ⟨valid,Graph.rescan valid.2,fun i =>
    (Layers.exact_roots (rs := rs) (fun j h => (ready j h).1) i).trans (targets i)⟩

end Tig.Numbered.Dictionary
