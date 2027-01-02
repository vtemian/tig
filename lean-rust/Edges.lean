import Reachable
import CodecCases

namespace Tig.Numbered.Dictionary

-- Projection.slot and slot-index. Only bucket keys are parsed as hex.
private def digit (n : Nat) : Option Nat :=
  if 48 ≤ n && n ≤ 57 then some (n-48)
  else if 65 ≤ n && n ≤ 70 then some (n-55)
  else if 97 ≤ n && n ≤ 102 then some (n-87)
  else none

def slotNumber (s : String) : Nat :=
  match utf8 s with
  | [a,b] => ((digit a.toNat).bind fun hi => (digit b.toNat).map (fun lo => hi * 16 + lo)).getD 0
  | _ => 0

def pathSlot (s : String) := ((SHA.digest (utf8 s)).headD 0).toNat

set_option maxRecDepth 4096 in
theorem slot_number (s : String) : slotNumber (slot s) = pathSlot s := by
  have small : ∀ i : Fin 256, slotNumber (String.mk (byteHex i.val.toUInt8)) = i.val := by
    decide
  unfold pathSlot slot utf8
  generalize (SHA.digest s.toUTF8.data.toList).headD 0 = b
  simpa using small ⟨b.toNat,b.toNat_lt⟩

abbrev Key := Nat × Nat

structure Info where
  kind : Nat := 0
  tag : Nat := 0
  parents : Key := (0,0)
  children : List Key := []

def children (a : Dictionary) (label : String → Nat) (items : Entries) : List Key :=
  items.map fun edge => (label edge.1,a.code edge.2)

def parentID (a : Dictionary) (s : String) := if s.isEmpty then 0 else a.code s

def snapshotInfo (a : Dictionary) (s : Snapshot) : Info :=
  ⟨3,0,(a.parentID s.first,a.parentID s.second),a.children slotNumber s.tree⟩

def bucketInfo (a : Dictionary) (items : Entries) : Info :=
  match items with
  | [] => {}
  | first :: _ => ⟨2,pathSlot first.1,(0,0),a.children pathSlot items⟩

-- Use the same parsers as the planner. A bucket's intrinsic slot comes
-- from its first path, independently of the link used to reach it.
def decode (a : Dictionary) (raw : Bytes) : Info :=
  match readSnapshot raw with
  | .ok s => a.snapshotInfo s
  | .error _ =>
    match strip "bucket" raw with
    | .ok body =>
      match readPairs false "" body (body.length+1) with
      | .ok items => a.bucketInfo items
      | .error _ => {}
    | .error _ => if (strip "blob" raw).isOk then {kind := 1} else {}

def info (a : Dictionary) (f : Probe.Files) (i : Nat) : Info :=
  match a.fetch f i with
  | some raw => a.decode raw
  | none => {}

theorem Source.info {a : Dictionary} {f g key raw} (src : a.Source f key raw)
    (grow : Extends f g) : a.info g (a.code key) = a.decode raw := by
  have found := (src.read (b := a) (fun _ _ h => h) grow).2.2.2
  rw [Dictionary.info,found]

theorem Leaf.info {a : Dictionary} {f g id} (leaf : a.Leaf f id) (grow : Extends f g) :
    a.info g (a.code id) = {kind := 1} := by
  obtain ⟨bytes,src⟩ := leaf
  rw [src.info grow,decode]
  cases snap : readSnapshot (tagged "blob" bytes) with
  | ok s =>
    have impossible := congrArg (List.take 1) (snapshot_inverse snap).1
    exact False.elim ((by decide : ([98] : Bytes) ≠ [115]) impossible)
  | error =>
    cases tag : strip "bucket" (tagged "blob" bytes) with
    | ok body =>
      have impossible := congrArg (List.take 2) (tag_sound tag)
      exact False.elim ((by decide : ([98,108] : Bytes) ≠ [98,117]) impossible)
    | error => simp [tag_exact]; rfl

private theorem decoded {items tag} (parse : readBucket (bucket items) tag = .ok items) :
    readPairs false "" (pairs items) ((pairs items).length+1) = .ok items := by
  unfold readBucket at parse
  rw [bucket,tag_exact] at parse
  cases h : readPairs false "" (pairs items) ((pairs items).length+1) with
  | error => simp [Bind.bind,Except.bind,h] at parse
  | ok xs =>
    simp [Bind.bind,Except.bind,h,pure,Except.pure] at parse
    split at parse
    · contradiction
    · split at parse
      · contradiction
      · cases parse
        rfl

theorem Branch.info {a : Dictionary} {f g e} (branch : a.Branch f e) (grow : Extends f g) :
    ∃ items : Entries, items ≠ [] ∧
      a.info g (a.code e.2) = ⟨2,slotNumber e.1,(0,0),a.children pathSlot items⟩ ∧
      ∀ p ∈ items, pathSlot p.1 = slotNumber e.1 ∧ a.Leaf f p.2 := by
  obtain ⟨items,src,parse,ne,all⟩ := branch
  have aligned (p) (mem : p ∈ items) : pathSlot p.1 = slotNumber e.1 := by
    rw [← slot_number,(all p mem).1]
  refine ⟨items,ne,?_,fun p h => ⟨aligned p h,(all p h).2⟩⟩
  rw [src.info grow,decode]
  cases snap : readSnapshot (bucket items) with
  | ok s =>
    have bad := (wrong_shapes items e.1).2.2
    rw [snap] at bad
    contradiction
  | error =>
    have tag : strip "bucket" (bucket items) = .ok (pairs items) := tag_exact _ _
    simp only [tag,decoded parse]
    cases items with
    | nil => contradiction
    | cons p ps => rw [bucketInfo,aligned p (by simp)]

theorem Root.info {a : Dictionary} {f g id} (root : a.Root f id) (grow : Extends f g) :
    ∃ s, a.info g (a.code id) = a.snapshotInfo s ∧ ∀ e ∈ s.tree, a.Branch f e := by
  obtain ⟨s,src,parse,children⟩ := root
  exact ⟨s,by rw [src.info grow,decode,parse],children⟩

-- Numeric checks in specs/Lib.antt. The kind and slot of the child
-- are obtained by following the numeric key through the file image.
abbrev Edge := Nat × Nat × Nat

def edge (a : Dictionary) (f : Probe.Files) (k : Key) : Edge :=
  let child := a.info f k.2
  (k.1,child.kind,child.tag)

def link (kind tag : Nat) (e : Edge) : Bool :=
  if kind == 2 then e.1 == tag && e.2.1 == 1
  else kind == 3 && e.2.1 == 2 && e.1 == e.2.2

def shape (kind n : Nat) : Bool :=
  if kind == 1 then n == 0 else if kind == 2 then n != 0 else kind == 3

def validLinks (a : Dictionary) (f : Probe.Files) (id : Nat) :=
  let node := a.info f id
  let edges := node.children.map (a.edge f)
  shape node.kind edges.length && edges.all (link node.kind node.tag)

theorem Leaf.valid {a : Dictionary} {f g id} (leaf : a.Leaf f id) (grow : Extends f g) :
    a.validLinks g (a.code id) = true := by
  simp [validLinks,leaf.info grow,shape]

theorem Branch.valid {a : Dictionary} {f g e} (branch : a.Branch f e) (grow : Extends f g) :
    a.validLinks g (a.code e.2) = true ∧
      ∀ k ∈ (a.info g (a.code e.2)).children, a.validLinks g k.2 = true := by
  obtain ⟨items,ne,decoded,all⟩ := branch.info grow
  simp only [validLinks,decoded,children,List.length_map,Bool.and_eq_true,List.all_eq_true,
    List.forall_mem_map]
  refine ⟨⟨by simp [shape,ne],fun p hp => ?_⟩,fun p hp => ?_⟩
  · obtain ⟨aligned,leaf⟩ := all p hp
    simp [edge,leaf.info grow,link,aligned]
  · simpa only [validLinks,List.length_map,Bool.and_eq_true,List.all_eq_true,List.forall_mem_map]
      using (all p hp).2.valid grow

theorem Root.valid {a : Dictionary} {f g id} (root : a.Root f id) (grow : Extends f g) :
    a.validLinks g (a.code id) = true ∧
    ∀ k ∈ (a.info g (a.code id)).children, a.validLinks g k.2 = true ∧
      ∀ child ∈ (a.info g k.2).children, a.validLinks g child.2 = true := by
  obtain ⟨s,decoded,all⟩ := root.info grow
  simp only [validLinks,decoded,snapshotInfo,children,List.length_map,Bool.and_eq_true,
    List.all_eq_true,List.forall_mem_map]
  refine ⟨⟨by simp [shape],fun e he => ?_⟩,fun e he => ?_⟩
  · obtain ⟨items,_,child,_⟩ := (all e he).info grow
    simp [edge,child,link]
  · simpa only [validLinks,List.length_map,Bool.and_eq_true,List.all_eq_true,List.forall_mem_map]
      using (all e he).valid grow

end Tig.Numbered.Dictionary
