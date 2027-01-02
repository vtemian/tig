import WireMaps

namespace Tig.Numbered.WireCache
open Correspondence WireIndex WireFrame

abbrev Table := Nat → Option Log.Target

def put (table : Table) (r : Entry) : Table :=
  fun i => if i = r.next then some (Log.target r) else table i

-- Rows are stored newest first as in audit. Trace and miss IDs retain
-- their execution order. On a hit no host exchange is admitted.
inductive Cached (a : Dictionary) (dir : UInt32) (batch : Batch) :
    List Entry → Table → List Nat → Trace → Prop where
  | cold : Cached a dir batch [] (fun _ => none) [] []
  | hit {rs table ids t} (r : Entry) : Cached a dir batch rs table ids t →
      table r.next = some (Log.target r) → Cached a dir batch (r::rs) table ids t
  | read {rs table ids t u} (r : Entry) (id : String) : Cached a dir batch rs table ids t →
      table r.next = none → a.lookup (utf8 id) = some r.next →
      Access.Targeted a dir batch id u (.ok (Log.target r)) →
      Cached a dir batch (r::rs) (put table r) (ids ++ [r.next]) (t ++ u)

variable {a b : Dictionary} {dir : UInt32} {batch : Batch} {rs : List Entry}
  {table : Table} {ids : List Nat} {t : Trace}

theorem cached_ids (h : Cached a dir batch rs table ids t) (q : Nat) :
    (q ∈ ids ↔ (table q).isSome = true) ∧ (q ∈ ids ↔ q ∈ rs.map Entry.next) := by
  induction h with
  | cold => simp
  | hit r _ hit ih =>
    by_cases same : q = r.next
    · subst q; simp [ih.1,hit]
    · simpa only [List.map_cons,List.mem_cons,same,false_or] using ih
  | read r _ _ _ _ _ ih =>
    by_cases same : q = r.next
    · simp [put,same]
    · simpa [same,put] using ih

theorem unique_ids (h : Cached a dir batch rs table ids t) : ids.Nodup := by
  induction h with
  | cold => exact .nil
  | hit _ _ _ ih => exact ih
  | read r _ old miss _ _ ih =>
    have absent : r.next ∉ _ := mt (cached_ids old r.next).1.mp (by simp [miss])
    exact List.nodup_append.mpr ⟨ih,by simp,by simp; grind⟩

theorem cache_all (h : Cached a dir batch rs table ids t) (holds : Nat → Log.Target → Prop)
    (keep : ∀ i value, table i = some value → holds i value) :
    ∀ r ∈ rs, holds r.next (Log.target r) := by
  induction h with
  | cold => simp
  | hit r _ found ih => exact List.forall_mem_cons.mpr ⟨keep _ _ found,ih keep⟩
  | read r _ _ miss _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨keep _ _ (by simp [put]),ih ?_⟩
    intro i value hit
    have ne : i ≠ r.next := by rintro rfl; rw [miss] at hit; contradiction
    exact keep _ _ (by simp [put,ne,hit])

theorem cache_bound (h : Cached a dir batch rs table ids t) (db : Nat → Log.Target)
    (hit : ∀ i value, table i = some value → db i = value) : Log.Bound db rs :=
  cache_all h (fun i value => db i = value) hit

theorem cache_source (h : Cached a dir batch rs table ids t) :
    Probe.Walk dir t ∧ ∀ i value, table i = some value →
      ∃ id before mid last, a.lookup (utf8 id) = some i ∧ t = before ++ mid ++ last ∧
        Probe.Walk dir before ∧ Access.Targeted a dir batch id mid (.ok value) ∧
        Probe.Walk dir last := by
  induction h with
  | cold => exact ⟨.still,by simp⟩
  | hit _ _ _ ih => exact ih
  | read r id _ _ key target ih =>
    refine ⟨ih.1.join target.walk,?_⟩
    intro i value hit
    unfold put at hit
    split at hit
    · next eq =>
      subst i
      cases hit
      exact ⟨id,_,_,[],key,by rw [List.append_nil],ih.1,target,.still⟩
    · obtain ⟨q,x,y,z,named,rfl,start,got,finish⟩ := ih.2 _ _ hit
      exact ⟨q,x,y,_,named,by rw [List.append_assoc],start,got,finish.join target.walk⟩

def Observed (a : Dictionary) (f : Probe.Files) (i : Nat) (value : Log.Target) :=
  ∃ id s, a.lookup (utf8 id) = some i ∧ Authenticated f id s ∧
    a.lookup (utf8 s.first) = some value.2.1 ∧ a.lookup (utf8 s.second) = some value.2.2.1 ∧
    value.1 = 3 ∧ value.2.2.2 = s.tree.length

theorem cache_objects {f} (h : Cached a dir [] rs table ids t)
    (stable : Probe.Stable dir f t) :
    ∀ i value, table i = some value → Observed a f i value := by
  intro i value hit
  obtain ⟨id,x,y,z,named,rfl,start,got,finish⟩ := (cache_source h).2 i value hit
  generalize eq : Except.ok value = out at got
  cases got with
  | failed => contradiction
  | read read first second =>
    cases eq
    obtain ⟨raw,found,hash,parse⟩ := read.success
    have file := (stable.between start finish).probe found
    rw [(snapshot_inverse parse).1] at file hash parse
    exact ⟨id,_,named,⟨file,hash,parse⟩,first,second,rfl,rfl⟩

theorem backed {f} (h : Cached a dir [] rs table ids t) (stable : Probe.Stable dir f t) :
    Correspondence.Backed f a rs :=
  cache_all h (Observed a f) (cache_objects h stable)

variable {es : List WireEvent} {footer stamp : Bytes}

theorem replay_checked (loaded : Replayed b a es footer rs stamp ids)
    (cache : Cached a dir batch rs table ids t) (name) :
    RefReplay.replay (Log.project name rs) = some (latest name rs) := by
  obtain ⟨_,_,ok⟩ := loaded.checked
  exact RefReplay.refinement (cache_bound cache (fun i => (table i).getD (0,0,0,0))
    (fun _ _ found => by simp [found])) ok name

def numeric (rs : List Entry) : Option Nat → Option Nat
  | none => some 0
  | some i => RefReplay.replay (Log.project i rs)

theorem map_replay (seed : a.Seeded) (loaded : Replayed b a es footer rs stamp ids)
    (cache : Cached a dir batch rs table ids t) (q) :
    a.lookup ((WireMaps.refs es)[q]?.getD []) = numeric rs (a.lookup q) := by
  have aligned : Correspondence.Aligned a es.reverse rs := by simpa using complete loaded.fields
  have head := replay_head seed aligned q
  rw [List.reverse_reverse] at head
  rw [WireMaps.refs_latest,head]
  cases hit : a.lookup q <;> simp [refID,numeric,hit,replay_checked loaded cache]

end Tig.Numbered.WireCache
