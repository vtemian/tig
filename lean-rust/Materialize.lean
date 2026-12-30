import Readback

namespace Tig

-- Lookups in a fresh batch are unambiguous. Subset allows reordering by
-- the installer, and does not rely on disjointness of hash preimages.
theorem lookup_member {α : Type} {b : List (String × α)} {k x} (ok : b.lookup k = some x) :
    (k,x) ∈ b := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp ok
  simp [eq]

theorem member_lookup {α : Type} {b : List (String × α)} {k x} (keys : (b.map Prod.fst).Nodup) (mem : (k,x) ∈ b) :
    b.lookup k = some x := by
  induction b with
  | nil => contradiction
  | cons p tail ih =>
    obtain ⟨key,value⟩ := p
    have parts := List.nodup_cons.mp (by simpa only [List.map_cons] using keys :
        (key :: tail.map Prod.fst).Nodup)
    rcases List.mem_cons.mp mem with eq | inside
    · cases eq; simp
    · have diff : k ≠ key := fun eq => parts.1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) inside)
      simp [List.lookup,beq_eq_false_iff_ne.mpr diff,ih parts.2 inside]

theorem Fresh.grows {f before after} (good : Fresh f after) (sub : before ⊆ after) :
    Extends (overlay f before) (overlay f after) := by
  intro key bytes _ old
  unfold overlay at old
  cases eq : before.lookup key with
  | none =>
    rw [eq] at old
    exact keep_old good old (.refl _)
  | some value =>
    rw [eq] at old
    cases old
    simp [overlay,member_lookup good.unique (sub (lookup_member eq))]

theorem Backed.flush {f batch id bytes} (h : Backed f batch id bytes) :
    Backed (overlay f batch) [] id bytes := ⟨h.1,h.2.1,.inr ⟨rfl,h.materialized⟩⟩

theorem flush_snapshot {f b id s}
    (read : Probe.inspect f (loadSnapshot b id) = .ok s) :
    Authenticated (overlay f b) id s := by
  obtain ⟨raw,obj,check⟩ := Probe.sequence read
  rw [Probe.inspect_lift] at check
  rw [(snapshot_inverse check).1] at obj check
  have data := load_backed obj
  exact ⟨data.materialized,data.2.1,check⟩

-- The field header is 64 bits. Bound the actual materialized objects
-- instead of imposing an impossible length bound on every Lean String.
def BoundedObjects (f : Probe.Files) : Prop :=
  ∀ key bytes, hexWord 64 key = true → f key = some bytes → bytes.length < 2^64

theorem Backed.size {f id bytes} (obj : Backed f [] id bytes) (limit : BoundedObjects f) :
    bytes.length < 2^64 := limit id bytes obj.1 (disk_only obj)

private theorem split_equal {a b : String} {left right : Bytes}
    (inj : Function.Injective utf8) (eq : frame a ++ left = frame b ++ right)
    (size : (frame a ++ left).length < 2^64) : a = b ∧ left = right := by
  have other := eq ▸ size
  simp only [frame,field,List.length_append,little_size] at size other
  have first := field_exact (utf8 a) left (by omega)
  rw [show field (utf8 a) ++ left = field (utf8 b) ++ right from eq,
      field_exact _ _ (by omega)] at first
  obtain ⟨bytes,tail⟩ := Prod.mk.inj (Except.ok.inj first)
  exact ⟨inj bytes.symm,tail.symm⟩

theorem pairs_equal {a b} (inj : Function.Injective utf8)
    (eq : pairs a = pairs b) (size : (pairs a).length < 2^64) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons h => cases h; simp [pairs,frame,field,little] at eq
  | cons h tail ih =>
    obtain ⟨name,id⟩ := h
    cases b with
    | nil => simp [pairs,frame,field,little] at eq
    | cons p rest =>
      obtain ⟨other,key⟩ := p
      simp only [pairs,List.append_assoc] at eq size
      obtain ⟨rfl,next⟩ := split_equal inj eq size
      simp only [List.length_append] at size
      obtain ⟨rfl,last⟩ := split_equal inj next (by rw [List.length_append]; omega)
      rw [ih last (by omega)]

theorem bucket_equal {a b} (inj : Function.Injective utf8)
    (eq : bucket a = bucket b) (size : (bucket a).length < 2^64) : a = b := by
  apply pairs_equal inj (List.append_cancel_left eq)
  simp only [bucket,tagged,List.length_append] at size
  omega

theorem snapshot_equal {a b} (inj : Function.Injective utf8)
    (eq : snapshot a = snapshot b) (size : (snapshot a).length < 2^64) : a = b := by
  obtain ⟨x,y,t⟩ := a
  obtain ⟨u,v,r⟩ := b
  simp only [snapshot,tagged,List.append_cancel_left_eq,List.append_assoc] at eq
  simp only [snapshot,tagged,List.length_append] at size
  obtain ⟨rfl,tail⟩ := split_equal inj eq (by simp only [List.length_append]; omega)
  obtain ⟨rfl,trees⟩ := split_equal inj tail (by simp only [List.length_append]; omega)
  rw [pairs_equal inj trees (by omega)]

end Tig
