import WireOpening
import Applied

namespace Tig.Numbered.WireCache
open Dictionary WireFrame Graph

variable {a b : Dictionary} {dir : UInt32} {rs : List Entry} {table : Table}
  {ids : List Nat} {t : Trace} {f g : Probe.Files} {db : Db}

theorem occurs_iff (i rs) : Layers.occurs i rs = true ↔ i ∈ rs.map Entry.next := by
  simp only [Layers.occurs,List.any_eq_true,beq_iff_eq,List.mem_map]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

private theorem named_code (seed : a.Seeded) (keep : a.Respects b) {s i}
    (hit : a.lookup (utf8 s) = some i) (ne : s ≠ "") : b.Named s ∧ b.code s = i := by
  obtain ⟨n,key⟩ := named seed s ne ⟨_,hit⟩
  cases Option.some.inj (hit.symm.trans key)
  have found := (keep _ _ key).1
  change (b.lookup (utf8 s)).getD 0 = n+1 at found
  cases got : b.lookup (utf8 s) with
  | none => rw [got] at found; contradiction
  | some j =>
    rw [got] at found
    change j = n+1 at found
    subst j
    exact ⟨⟨n,got⟩,by simp [Dictionary.code,got]⟩

private theorem parent (seed : a.Seeded) (keep : a.Respects b) {s i}
    (hit : a.lookup (utf8 s) = some i) : b.parentID s = i := by
  unfold parentID
  split
  · next blank =>
    rw [empty_expected blank] at hit
    exact Option.some.inj (seed.1.symm.trans hit)
  · next ne => exact (named_code seed keep hit (by rintro rfl; contradiction)).2

-- The old dictionary supplies the token numbers and the old files
-- supply the cache hits. Decode in an independently extended image.
theorem projected_roots (seed : a.Seeded) (cache : Cached a dir [] rs table ids t)
    (stable : Probe.Stable dir f t) (grow : Extends f g) (keep : a.Respects b)
    (roots : ∀ i, (Layers.occurs i rs = true → db i = i) ∧
      (kind (b.codec g) (db i) = 3 → Layers.occurs i rs = true)) :
    Log.Bound (Disk.target (b.codec g) db) rs ∧ Disk.Exact (b.codec g) db ids := by
  have observed (i value) (hit : table i = some value) :
      Disk.target (b.codec g) db i = value ∧ kind (b.codec g) (db i) = 3 := by
    obtain ⟨id,s,key,auth,first,second,tag,width⟩ := cache_objects cache stable i value hit
    have ne : id ≠ "" := by
      intro eq
      have len := address_length (snapshot s)
      rw [auth.2.1,eq] at len
      contradiction
    obtain ⟨name,code⟩ := named_code seed keep key ne
    have src : b.Source f id (snapshot s) := ⟨name,auth.2.1,auth.1⟩
    have present : Grant.Present b db id := by
      rw [Grant.Present,code]
      exact (roots i).1 ((occurs_iff i rs).mpr ((cached_ids cache i).2.mp
        ((cached_ids cache i).1.mpr (by simp [hit]))))
    have same := Grant.observed src auth.2.2 grow present
    rw [code,parent seed keep first,parent seed keep second,← tag,← width] at same
    exact ⟨same.1,same.2.trans tag⟩
  refine ⟨cache_bound cache _ (fun i value hit => (observed i value hit).1),?_⟩
  intro i
  constructor
  · exact fun target => (cached_ids cache i).2.mpr ((occurs_iff i rs).mp ((roots i).2 target))
  · intro mem
    obtain ⟨value,hit⟩ := Option.isSome_iff_exists.mp ((cached_ids cache i).1.mp mem)
    exact (observed i value hit).2

def Recovered (b : Dictionary) (f g : Probe.Files) (rs : List Entry) (ids : List Nat)
    (hash : Disk.Seal) :=
  let c := b.codec g
  let db := Layers.index (b.available f) c rs
  let d : Disk.Image := ⟨db,rs,cursor rs⟩
  Layers.Backed (b.available f) db ∧ Disk.Exact c db ids ∧
    Disk.Passes c d ids ∧ Disk.Ready c hash d

-- Use the actual ordered list of cache misses, including the original
-- recovery footer check. Other objects may have appeared since replay.
theorem reconstructed_index {source es footer stamp hash} (seed : a.Seeded)
    (loaded : Replayed source a es footer rs stamp ids)
    (cache : Cached a dir [] rs table ids t)
    (stable : Probe.Stable dir f t) (grow : Extends f g) (keep : a.Respects b)
    (cover : ∀ id, WireIndex.Listed (utf8 id) es → b.Root f id)
    (digests : Disk.Digests hash rs) : Recovered b f g rs ids hash := by
  have aligned : Correspondence.Aligned a es.reverse rs :=
    by simpa using Correspondence.complete loaded.fields
  have usable (i) (hit : Layers.occurs i rs = true) :
      b.available f i = true ∧ Object (b.codec g) (Layers.parts (b.available f) (b.codec g)) i i := by
    have inLog := (occurs_iff i rs).mp hit
    obtain ⟨value,found⟩ := Option.isSome_iff_exists.mp
      ((cached_ids cache i).1.mp ((cached_ids cache i).2.mpr inLog))
    obtain ⟨id,s,key,auth,_⟩ := cache_objects cache stable i value found
    have live := (WireIndex.occurs aligned (utf8 id)).mpr ⟨i,key,inLog⟩
    rw [List.reverse_reverse] at live
    have ne : id ≠ "" := by
      intro eq
      have len := address_length (snapshot s)
      rw [auth.2.1,eq] at len
      contradiction
    rw [← (named_code seed keep key ne).2]
    exact ((cover id live).indexed grow).2
  obtain ⟨has,well⟩ := Layers.indexed usable
  obtain ⟨bound,exactIDs⟩ := projected_roots seed cache stable grow keep
    (Layers.membership (b.available f) (b.codec g) rs)
  obtain ⟨n,_,ok⟩ := loaded.checked
  let d : Disk.Image := ⟨Layers.index (b.available f) (b.codec g) rs,rs,cursor rs⟩
  have pass : Disk.Passes (b.codec g) d ids := by
    refine ⟨rescan well,?_⟩
    change Log.recover (cursor rs) rs ids = true
    rw [(Log.checked.mp ok).2.2.1]
    exact ok
  exact ⟨has,exactIDs,pass,Disk.sound bound digests exactIDs pass⟩

end Tig.Numbered.WireCache
