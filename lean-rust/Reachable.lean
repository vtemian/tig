import Intern

namespace Tig.Numbered.Dictionary

theorem Keeps.trans {a b d} (ab : Keeps a b) (bd : Keeps b d) : Keeps a d :=
  fun s i found => bd s i (ab s i found)

theorem Named.keep {a b : Dictionary} {s} (mem : a.Named s) (ab : Keeps a b) : b.Named s := by
  obtain ⟨i,h⟩ := mem
  exact ⟨i,ab _ _ h⟩

-- An actual reverse lookup followed by a read from the file image.
def fetch (a : Dictionary) (f : Probe.Files) (i : Nat) : Option Bytes := do
  let name ← a.names[i]?
  let id ← string? name
  f id

def Source (a : Dictionary) (f : Probe.Files) (key : String) (raw : Bytes) :=
  a.Named key ∧ address raw = key ∧ f key = some raw

-- The old number still locates the exact authenticated bytes after both
-- the dictionary and the immutable object store have grown.
theorem Source.read {a b : Dictionary} {f g key raw} (src : a.Source f key raw)
    (keep : Keeps a b) (grow : Extends f g) :
    0 < a.code key ∧ b.code key = a.code key ∧
    b.lookup (utf8 (address raw)) = some (a.code key) ∧
    b.fetch g (a.code key) = some raw := by
  obtain ⟨mem,hash,stored⟩ := src
  have found := keep _ _ mem.assigned.1
  have read := grow _ _ (hash ▸ address_valid raw) stored
  refine ⟨?_,(stable keep mem).symm,hash.symm ▸ found,?_⟩
  · obtain ⟨i,h⟩ := mem
    simp [code,h]
  · simp [fetch,(b.faithful _ _).mp found,decoded_utf8,read]

def Leaf (a : Dictionary) (f : Probe.Files) (key : String) :=
  ∃ data, a.Source f key (tagged "blob" data)

def Branch (a : Dictionary) (f : Probe.Files) (edge : String × String) :=
  ∃ items, a.Source f edge.2 (bucket items) ∧
    readBucket (bucket items) edge.1 = .ok items ∧ items ≠ [] ∧
    ∀ item ∈ items, slot item.1 = edge.1 ∧ a.Leaf f item.2

def Root (a : Dictionary) (f : Probe.Files) (key : String) :=
  ∃ s, a.Source f key (snapshot s) ∧ readSnapshot (snapshot s) = .ok s ∧
    ∀ edge ∈ s.tree, a.Branch f edge

-- Combine finitely many requirements into one table, even when roots
-- share buckets or paths share blobs. Each requirement survives extension.
private def Gather (P : Dictionary → Prop) :=
  ∀ a : Dictionary, a.Seeded → ∃ d, Keeps a d ∧ ∀ b, Keeps d b → P b

private theorem together {α : Type} (P : α → Dictionary → Prop) (xs : List α)
    (each : ∀ x ∈ xs, Gather (P x)) : Gather (fun a => ∀ x ∈ xs, P x a) := by
  induction xs with
  | nil => exact fun a _ => ⟨a,fun _ _ h => h,by simp⟩
  | cons x xs ih =>
    intro a seed
    obtain ⟨b,ab,first⟩ := each x (by simp) a seed
    obtain ⟨c,bc,rest⟩ := ih (fun y mem => each y (List.mem_cons_of_mem _ mem)) b (seed.grow ab)
    refine ⟨c,ab.trans bc,fun d cd y mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · exact first d (bc.trans cd)
    · exact rest d cd y tail

private theorem gather_id {key : String} {raw} (hash : address raw = key) :
    Gather (fun a => a.Named key) := by
  intro a seed
  obtain ⟨found,keep,_⟩ := interned a (utf8 key)
  have present : key ≠ "" := by
    intro blank
    have size := address_length raw
    rw [hash,blank] at size
    contradiction
  have mem := named (seed.grow keep) key present ⟨_,found⟩
  exact ⟨_,keep,fun _ later => mem.keep later⟩

private theorem gather_bucket {f edge} (ok : BucketBacked f edge) :
    Gather (fun a => a.Branch f edge) := by
  obtain ⟨items,stored,parse,nonempty,all⟩ := ok
  have blobs : Gather (fun a => ∀ item ∈ items, a.Leaf f item.2) := by
    apply together (fun item a => a.Leaf f item.2) items
    intro item inside a seed
    obtain ⟨data,file⟩ := (all item inside).2
    obtain ⟨d,ad,blob⟩ := gather_id file.2.1 a seed
    exact ⟨d,ad,fun b db => ⟨data,blob b db,file.2.1,disk_only file⟩⟩
  intro a seed
  obtain ⟨b,ab,key⟩ := gather_id stored.2.1 a seed
  obtain ⟨c,bc,leaves⟩ := blobs b (seed.grow ab)
  exact ⟨c,ab.trans bc,fun d cd => ⟨items,⟨key d (bc.trans cd),stored.2.1,disk_only stored⟩,
    parse,nonempty,fun item inside => ⟨(all item inside).1,leaves d cd item inside⟩⟩⟩

private theorem gather_root {f id} (ok : TreeBacked f id) :
    Gather (fun a => a.Root f id) := by
  obtain ⟨s,⟨file,hash,parse⟩,children⟩ := ok
  intro a seed
  obtain ⟨b,ab,key⟩ := gather_id hash a seed
  obtain ⟨c,bc,all⟩ := together (fun edge d => d.Branch f edge) s.tree
    (fun e h => gather_bucket (children e h)) b (seed.grow ab)
  exact ⟨c,ab.trans bc,fun d cd => ⟨s,⟨key d (bc.trans cd),hash,file⟩,parse,all d cd⟩⟩

theorem published_iff (a : Dictionary) (seed : a.Seeded) (v : View) (id : String) :
    published (a.code id) (entries (a.index seed) v.rows.reverse) = a.code id ↔
      seen v.log id = true := by
  have pos : 0 < a.code id := Nat.pos_of_ne_zero ((a.index seed).positive id)
  change published ((a.index seed).id id) _ = _ ↔ _
  rw [published_exact]
  change (if seen v.log id then a.code id else 0) = a.code id ↔ _
  split <;> simp_all [Ne.symm (Nat.ne_of_gt pos)]

theorem recovered_graph {f bytes} (ok : Probe.inspect f recoverPlan = .ok (.answer bytes))
    (a : Dictionary) (seed : a.Seeded) :
    ∃ (v : View) (d : Dictionary) (good : d.Seeded),
      OnDisk f v ∧ bytes = jsonObject v.refs ∧ a.Keeps d ∧ d.Covers v.rows.reverse ∧
      audit (entries (d.index good) v.rows.reverse) = true ∧
      ∀ b (later : d.Keeps b),
        entries (d.index good) v.rows.reverse = entries (b.index (good.grow later)) v.rows.reverse ∧
        ∀ id, published (d.code id) (entries (d.index good) v.rows.reverse) = d.code id →
          b.Root f id := by
  obtain ⟨v,disk,all,rfl⟩ := recover_iff.mp ok
  obtain ⟨base,old,rows,checked,_⟩ := opened (open_iff.mpr disk) a seed
  obtain ⟨d,keep,roots⟩ := together (fun e b => b.Root f e.next) v.log
    (fun e h => gather_root (all e h)) _ base
  have good := base.grow keep
  have cover : d.Covers v.rows.reverse := fun s h => (rows s h).keep keep
  rw [entries_kept base keep rows] at checked
  refine ⟨v,d,good,disk,rfl,old.trans keep,cover,checked,fun b later =>
    ⟨entries_kept good later cover,fun id pub => ?_⟩⟩
  obtain ⟨e,mem,hit⟩ := List.any_eq_true.mp ((published_iff d good v id).mp pub)
  rw [← beq_iff_eq.mp hit]
  exact roots b later e mem

end Tig.Numbered.Dictionary
