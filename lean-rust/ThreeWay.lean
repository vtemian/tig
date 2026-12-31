import Manifest
import Guard

namespace Tig

theorem set_keys (xs : List String) : (Std.TreeSet.ofList xs).toList.Nodup := by
  unfold List.Nodup
  refine List.Pairwise.imp ?_ (Std.TreeSet.distinct_toList (t := Std.TreeSet.ofList xs compare))
  intro a b ne eq
  subst b
  exact ne (by simp)

theorem plan_keys {b x y changes} (ok : plan b x y = .ok changes) :
    (changes.map Prod.fst).Nodup := by
  have sub (ks : List String) :
      ((ks.filterMap (delta b x y)).map Prod.fst).Sublist ks := by
    induction ks with
    | nil => exact .slnil
    | cons k ks ih =>
      rw [List.filterMap_cons]
      cases h : delta b x y k with
      | none => exact .cons _ ih
      | some pair =>
        have eq : pair.1 = k := by
          unfold delta at h
          cases e : decision b x y k <;> simp [e] at h
          grind
        simp only [List.map_cons,eq]
        exact .cons₂ _ ih
  simp only [plan] at ok
  split at ok
  · cases ok
    exact (set_keys _).sublist (sub _)
  · contradiction

-- Work with the payloads themselves. Equality of IDs reflects equality
-- of two blobs already backed by the same file map, even without any
-- assumption about the digest being injective.
theorem ValueAt.compare {f s t path a b}
    (left : ValueAt f s path a) (right : ValueAt f t path b) :
    (a.map blobKey == b.map blobKey) = (a == b) := by
  by_cases same : a = b
  · simp [same]
  · have diff : a.map blobKey ≠ b.map blobKey := by
      intro eq
      apply same
      cases a <;> cases b <;> simp at eq ⊢
      next x y =>
        have l := left.2 x rfl
        rw [eq] at l
        exact List.append_cancel_left (l.unique (right.2 y rfl))
    rw [beq_eq_false_iff_ne.mpr diff,beq_eq_false_iff_ne.mpr same]

def mergeData (b x y : Option Bytes) : Option (Option Bytes) :=
  if x == y || y == b then some x else if x == b then some y else none

private theorem chosen {f sb sx sy path b x y z}
    (vb : ValueAt f sb path b) (vx : ValueAt f sx path x) (vy : ValueAt f sy path y)
    (ok : merge (b.map blobKey) (x.map blobKey) (y.map blobKey) = some z) :
    ∃ data, mergeData b x y = some data ∧ z = data.map blobKey ∧
      ∀ bs, data = some bs → Backed f [] (blobKey bs) (tagged "blob" bs) := by
  rw [merge,vx.compare vb,vy.compare vb,vx.compare vy] at ok
  unfold mergeData
  unfold resolve at ok
  by_cases h : (x == y || y == b) = true
  · rw [if_pos h] at ok ⊢
    exact ⟨x,rfl,(Option.some.inj ok).symm,vx.2⟩
  · rw [if_neg h] at ok ⊢
    by_cases eq : (x == b) = true
    · rw [if_pos eq] at ok ⊢
      exact ⟨y,rfl,(Option.some.inj ok).symm,vy.2⟩
    · rw [if_neg eq] at ok
      contradiction

private theorem merged_location {f v name expected incoming g edits p path s data}
    (edit : Probe.inspect f (View.edit v name expected incoming g [] edits) = .ok p)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch))
    (auth : Authenticated f expected s) (parent : TreeBacked f expected)
    (prior : ValueAt f s path data) (keys : (edits.map Prod.fst).Nodup) :
    Located (overlay f p.batch) p.target.tree path
      ((edits.reverse.lookup path).getD (data.map blobKey)) := by
  cases h : edits.reverse.lookup path with
  | some id =>
    exact edit_effect (.empty _) parent edit inj limit keys (List.mem_reverse.mp (lookup_member h))
  | none =>
    apply edit_retains (.empty _) parent edit inj limit auth prior.1
    intro mem
    obtain ⟨pair,member,eq⟩ := List.mem_map.mp mem
    exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp h pair (List.mem_reverse.mpr member)) eq.symm

-- Four actual queries for every path. The destination can be a new view
-- on a later file map. Independent addition, agreement and deletion all
-- use the same equation, with absence distinct from a zero-length blob.
theorem merge_queries {f v name expected incoming guard p g w}
    (old : ClosedLog f (View.log v))
    (ok : Probe.inspect f (View.mergeInto v name expected incoming guard) = .ok p)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch))
    (keep : Extends (overlay f p.batch) g) (pub : seen (View.log w) p.row.next = true) :
    ∃ shared, (∀ id, Maximal v.log expected incoming id ↔ id = shared) ∧
      ∀ path, ∃ b x y z,
        Probe.inspect f (v.cat shared path) = expectedRead b ∧
        Probe.inspect f (v.cat expected path) = expectedRead x ∧
        Probe.inspect f (v.cat incoming path) = expectedRead y ∧
        mergeData b x y = some z ∧ Probe.inspect g (w.cat p.row.next path) = expectedRead z := by
  obtain ⟨_,shared,b,x,y,edits,sole,rb,rx,ry,planned,decisions,edit⟩ := merge_origin ok
  have ready := merge_ready old ok inj limit
  have kept := ready.fresh.preserves (List.Subset.refl _)
  have size := limit.prior kept
  refine ⟨shared,sole,?_⟩
  intro path
  obtain ⟨_,db,_,_,vb,hb,qb⟩ := listed_payload old rb inj size path
  obtain ⟨_,dx,auth,parent,vx,hx,qx⟩ := listed_payload old rx inj size path
  obtain ⟨_,dy,_,_,vy,hy,qy⟩ := listed_payload old ry inj size path
  have choice := decisions path
  rw [decision,hb,hx,hy] at choice
  obtain ⟨dz,merged,whereAt,stored⟩ := chosen vb vx vy choice
  have loc := merged_location edit inj limit auth parent vx (plan_keys planned)
  rw [whereAt] at loc
  exact ⟨db,dx,dy,dz,qb,qx,qy,merged,loc.query ready.target ready.tree
    (fun bs eq => kept.backed (stored bs eq)) inj limit keep pub⟩

def mergePlan (name expected incoming : String) (guard : Option String) : Probe Plan := do
  let v ← openView
  return .publish (← v.mergeInto name expected incoming guard)

theorem dispatch_merge (dir name expected incoming) :
    dispatch dir ["merge",name,expected,incoming] =
      repository dir false (fun _ => mergePlan name expected incoming none) := rfl

theorem dispatch_required (dir name expected incoming id) :
    dispatch dir ["merge",name,expected,incoming,"--require",id] =
      repository dir false (fun _ => mergePlan name expected incoming (some id)) := rfl

theorem merge_after_restart {name expected incoming guard f writer before p}
    (names : Probe.Names f)
    (planRun : Script.Runs (Probe.run writer (mergePlan name expected incoming guard)) before (.ok (.publish p)))
    (reads : Probe.Reads writer f before)
    (healthy : ∀ v, Probe.inspect f openView = .ok v → ClosedLog f v.log)
    (inj : Function.Injective utf8) (fits : ShortStrings) (limit : BoundedObjects (overlay f p.batch))
    {t reply start i d l g}
    (ack : Script.Runs (finish writer (.ok (.publish p))) t (.ok reply))
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) (freshNames : Probe.Names g) :
    reply = idLine p.row.next ∧ (∀ id, guard = some id → id = p.row.next) ∧
    ∃ v shared, Probe.inspect f openView = .ok v ∧
      (∀ id, Maximal v.log expected incoming id ↔ id = shared) ∧
      ∀ path, ∃ b x y z,
        Probe.inspect f (v.cat shared path) = expectedRead b ∧
        Probe.inspect f (v.cat expected path) = expectedRead x ∧
        Probe.inspect f (v.cat incoming path) = expectedRead y ∧
        mergeData b x y = some z ∧ ∀ fd trace result,
          Script.Runs (Probe.run fd (catPlan p.row.next path)) trace result →
          Probe.Reads fd g trace → result = catReply z := by
  obtain ⟨v,opened,rest⟩ := Probe.sequence (Probe.reads_refine _ names planRun reads)
  obtain ⟨_,planned,out⟩ := Probe.sequence rest
  cases out
  have old := healthy v opened
  have ready := merge_ready old planned inj limit
  obtain ⟨receipt,keep,w,openW,_,_,pub⟩ :=
    ready.reopened fits (.inr opened) old ack later survives saved file
  obtain ⟨shared,sole,all⟩ := merge_queries old planned inj limit keep pub
  refine ⟨receipt,fun _ eq => p.guarded ((merge_fresh planned).2.trans eq),v,shared,opened,sole,?_⟩
  intro path
  obtain ⟨b,x,y,z,qb,qx,qy,merged,answer⟩ := all path
  exact ⟨b,x,y,z,qb,qx,qy,merged,fun _ _ _ => later_cat openW answer freshNames⟩

end Tig
