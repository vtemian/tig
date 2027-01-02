import Rebuilt

namespace Tig.Numbered.Dictionary

-- Use the finite dictionary for all spellings, including zero and
-- arbitrary byte strings. Positive object codes agree with this lookup.
def resolve (a : Dictionary) (key : Bytes) := (a.lookup key).getD 0

def Respects (a b : Dictionary) :=
  ∀ key i, a.lookup key = some i → b.resolve key = i ∧ b.bytesOf i = key

theorem respects {a b} (keep : Keeps a b) : Respects a b := by
  intro key i h
  have found := keep _ _ h
  simp [resolve,bytesOf,found,(b.faithful _ _).mp found]

theorem kept (a : Dictionary) (keys : List Bytes) : a.Respects (a.extend keys) :=
  respects (a.extended keys).1

theorem interned_name {a b : Dictionary} {key i}
    (ok : a.Respects b) (hit : a.lookup key = some i) : b.bytesOf (b.resolve key) = key := by
  rw [(ok key i hit).1,(ok key i hit).2]

theorem distinct {a : Dictionary} {x y} (left : a.bytesOf (a.resolve x) = x)
    (right : a.bytesOf (a.resolve y) = y) (same : a.resolve x = a.resolve y) : x = y :=
  left.symm.trans ((congrArg a.bytesOf same).trans right)

theorem positive {a : Dictionary} {raw key} (zero : a.bytesOf 0 = [])
    (hit : a.bytesOf (a.resolve key) = key) (id : key = utf8 (address raw)) :
    a.resolve key ≠ 0 := by
  intro bad
  rw [bad,zero,id] at hit
  have empty : "" = address raw := utf8_injective hit
  have len := address_length raw
  rw [← empty] at len
  contradiction

def CoversGraph (a : Dictionary) (f : Probe.Files) (j : Journal) :=
  ∀ e ∈ j, a.Root f e.next

theorem CoversGraph.seen {a : Dictionary} {f j id} (all : a.CoversGraph f j)
    (hit : Tig.seen j id = true) : a.Root f id := by
  obtain ⟨e,mem,h⟩ := List.any_eq_true.mp hit
  rw [← beq_iff_eq.mp h]
  exact all e mem

-- Collect the spellings by following the actual bytes of every event.
-- No global enumeration of the directory, including orphans, is needed.
def below (f : Probe.Files) (edge : String × String) : List String :=
  edge.2 :: (match f edge.2 with
    | none => []
    | some raw => match readBucket raw edge.1 with
      | .error _ => []
      | .ok entries => entries.map Prod.snd)

def graphKeys (f : Probe.Files) (id : String) : List String :=
  id :: (match f id with
    | none => []
    | some raw => match readSnapshot raw with
      | .error _ => []
      | .ok s => s.tree.flatMap (below f))

theorem located {a : Dictionary} {f id} (tree : TreeBacked f id)
    (all : ∀ s ∈ graphKeys f id, a.Named s) : a.Root f id := by
  obtain ⟨s,⟨file,hash,parse⟩,children⟩ := tree
  refine ⟨s,⟨all _ (.head _),hash,file⟩,parse,fun e mem => ?_⟩
  have names (k) (hit : k ∈ below f e) : a.Named k := by
    apply all
    rw [graphKeys,file]
    exact .tail _ (by simp only [parse]; exact List.mem_flatMap.mpr ⟨e,mem,hit⟩)
  obtain ⟨items,obj,decoded,ne,leaves⟩ := children e mem
  refine ⟨items,⟨names _ (.head _),obj.2.1,disk_only obj⟩,decoded,ne,fun p hp => ?_⟩
  obtain ⟨aligned,bytes,blob⟩ := leaves p hp
  refine ⟨aligned,bytes,⟨names _ ?_,blob.2.1,disk_only blob⟩⟩
  rw [below,disk_only obj]
  exact .tail _ (by simp only [decoded]; exact List.mem_map_of_mem hp)

theorem graph_valid {f id} (tree : TreeBacked f id) :
    ∀ s ∈ graphKeys f id, hexWord 64 s = true := by
  obtain ⟨s,⟨file,hash,parse⟩,children⟩ := tree
  simp only [graphKeys,file,parse,List.forall_mem_cons,List.forall_mem_flatMap]
  refine ⟨hash ▸ address_valid _,?_⟩
  intro e h
  obtain ⟨items,obj,decoded,_,leaves⟩ := children e h
  simp only [below,disk_only obj,decoded,List.forall_mem_cons,List.forall_mem_map]
  refine ⟨obj.1,fun p mem => ?_⟩
  obtain ⟨_,_,blob⟩ := leaves p mem
  exact blob.1

theorem complete {f j} (closed : ClosedLog f j) (a : Dictionary) (seed : a.Seeded) :
    ∃ b, a.Keeps b ∧ ∀ c, b.Keeps c → c.CoversGraph f j := by
  let keys := j.flatMap fun e => graphKeys f e.next
  obtain ⟨keeps,assigned⟩ := a.extended (keys.map utf8)
  refine ⟨_,keeps,fun c more e h => located (closed e h) ?_⟩
  intro s hit
  have valid := graph_valid (closed e h) s hit
  have nonempty : s ≠ "" := by intro eq; rw [eq] at valid; contradiction
  have key : s ∈ keys := List.mem_flatMap.mpr ⟨e,h,hit⟩
  exact (named (seed.grow keeps) s nonempty (assigned _ (List.mem_map_of_mem key))).keep more

theorem both {f g old new} (before : ClosedLog f old) (after : ClosedLog g new)
    (a : Dictionary) (seed : a.Seeded) :
    ∃ b, a.Keeps b ∧ ∀ c, b.Keeps c → c.CoversGraph f old ∧ c.CoversGraph g new := by
  obtain ⟨b,ab,one⟩ := complete before a seed
  obtain ⟨c,bc,two⟩ := complete after b (seed.grow ab)
  exact ⟨c,ab.trans bc,fun d cd => ⟨one d (bc.trans cd),two d cd⟩⟩

end Tig.Numbered.Dictionary
