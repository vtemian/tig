import PathEffects
import LogCodec
import RoundTrip

namespace Tig.Query
open PathEffects
attribute [local instance] probeLaws

def Field (root : Bool) (p : String × String) :=
  (if root then hexWord 2 p.1 else validPath p.1) = true ∧ hexWord 64 p.2 = true

def Shape (root : Bool) (items : Entries) :=
  Sorted items ∧ ∀ p ∈ items, Field root p

theorem shape {root prev items} (ok : Checked root prev items) :
    Shape root items ∧ ∀ p ∈ items, prev < p.1 := by
  induction items generalizing prev with
  | nil => simp [Shape,Sorted]
  | cons p tail ih =>
    obtain ⟨k,v⟩ := p
    obtain ⟨check,rest⟩ := ok
    obtain ⟨⟨sorted,fields⟩,after⟩ := ih rest
    have facts : prev < k ∧ Field root (k,v) := by
      unfold entryCheck at check
      split at check
      · contradiction
      · next good =>
        simp at good
        cases root <;> simp at check <;> simp [Field,good] <;> grind
    exact ⟨⟨List.pairwise_cons.mpr ⟨after,sorted⟩,List.forall_mem_cons.mpr ⟨facts.2,fields⟩⟩,
      List.forall_mem_cons.mpr ⟨facts.1,before_all facts.1 after⟩⟩

theorem root_shape {raw s} (ok : readSnapshot raw = .ok s) : Shape true s.tree :=
  (shape (snapshot_inverse ok).2.2).1

theorem bucket_shape {raw tag items} (ok : readBucket raw tag = .ok items) :
    Shape false items := (shape (bucket_inverse ok).2.1).1

theorem numeric_shape {raw tag items} (ok : Numbered.Realize.validate raw tag = some items) :
    Shape false items := by
  obtain ⟨_,_,_,_,_,parsed⟩ := Numbered.Realize.decoded (Numbered.Realize.validated ok).1
  exact (shape (pairs_inverse parsed).2).1

-- The outer option distinguishes a failed disk query from a missing
-- path in a successfully decoded (possibly absent) bucket.
def contents (f : Probe.Files) (tag : String) : Option String → Option Entries
  | none => some []
  | some id => (f id).bind fun raw =>
    if address raw = id then (readBucket raw tag).toOption else none

def get (f : Probe.Files) (tree : Entries) (q : String) :=
  (contents f (slot q) (tree.lookup (slot q))).map fun m => m.lookup q

def Reads (f : Probe.Files) (q : String) : Option String → Option String → Prop
  | none, value => none = value
  | some id, value => ∀ raw entries, f id = some raw →
      readBucket raw (slot q) = .ok entries → entries.lookup q = value

def Linked (f : Probe.Files) (tree : Entries) :=
  ∀ e ∈ tree, BucketBacked f e

theorem located {f tree q v} (h : OriginalAt f tree q v) :
    get f tree q = some v ∧ ∀ g, Extends f g → Reads g q (tree.lookup (slot q)) v := by
  rcases h with ⟨miss,rfl⟩ | ⟨id,m,edge,obj,parsed,rfl⟩
  · rw [get,miss,contents]
    exact ⟨rfl,fun _ _ => rfl⟩
  · rw [get,edge,contents,disk_only obj]
    refine ⟨by simp [obj.2.1,parsed,Except.toOption],?_⟩
    intro g grow raw other present read
    cases Option.some.inj (present.symm.trans (disk_only (grow.backed obj)))
    cases Except.ok.inj (read.symm.trans parsed)
    rfl

theorem observe_path {f tree} (all : Linked f tree) (q : String) :
    ∃ value, OriginalAt f tree q value ∧ get f tree q = some value ∧
      ∀ g, Extends f g → Reads g q (tree.lookup (slot q)) value := by
  suffices ∃ value, OriginalAt f tree q value by
    obtain ⟨value,h⟩ := this
    exact ⟨value,h,located h⟩
  cases h : tree.lookup (slot q) with
  | none => exact ⟨none,.inl ⟨h,rfl⟩⟩
  | some id =>
    obtain ⟨items,obj,parse,_⟩ := all _ (lookup_member h)
    exact ⟨items.lookup q,.inr ⟨id,items,h,obj,parse,rfl⟩⟩

theorem result {f tree q v} (all : Linked f tree) (reads : Reads f q (tree.lookup (slot q)) v) :
    get f tree q = some v := by
  suffices OriginalAt f tree q v from (located this).1
  cases h : tree.lookup (slot q) with
  | none => rw [h] at reads; exact .inl ⟨h,Eq.symm reads⟩
  | some id =>
    rw [h] at reads
    obtain ⟨items,obj,parse,_⟩ := all _ (lookup_member h)
    exact .inr ⟨id,items,h,obj,parse,reads _ _ (disk_only obj) parse⟩

theorem loaded {f : Probe.Files} {tree inputs q v items}
    (cache : ∀ p ∈ (inputs : Batch), f p.1 = some p.2)
    (reads : Reads f q (List.lookup (slot q) tree) v)
    (ok : original tree inputs (slot q) = .ok items) :
    Sorted items ∧ items.lookup q = v := by
  unfold original at ok
  cases edge : tree.lookup (slot q) with
  | none =>
    rw [edge] at ok reads
    cases ok
    exact ⟨.nil,reads⟩
  | some id =>
    rw [edge] at ok reads
    simp only at ok
    cases hit : inputs.lookup id with
    | none => rw [hit] at ok; contradiction
    | some raw =>
      simp only [hit] at ok
      obtain ⟨bytes,verifiedRaw,parsed⟩ := result_step ok
      unfold verified at verifiedRaw
      split at verifiedRaw
      · cases verifiedRaw
        exact ⟨(bucket_shape parsed).1,reads raw items (cache _ (lookup_member hit)) parsed⟩
      · contradiction

def lookupID (f : Probe.Files) (id q : String) :=
  (f id).bind fun raw => if address raw = id then
    (readSnapshot raw).toOption.bind fun s => get f s.tree q
    else none

theorem by_id {f : Probe.Files} {raw id s} (file : f id = some raw)
    (hash : address raw = id) (parse : readSnapshot raw = .ok s) (q) :
    lookupID f id q = get f s.tree q := by
  simp [lookupID,file,hash,parse,Except.toOption]

theorem remembered {f g id} (tree : TreeBacked f id) (grow : Extends f g) (q) :
    lookupID g id q = lookupID f id q := by
  obtain ⟨s,file,all⟩ := tree
  obtain ⟨v,_,old,later⟩ := observe_path all q
  rw [by_id file.1 file.2.1 file.2.2,by_id (grow.auth file).1 file.2.1 file.2.2,old]
  exact result (fun e h => grow.bucket (all e h)) (later g grow)

theorem placement {raw tag items q id} (parsed : readBucket raw tag = .ok items)
    (hit : items.lookup q = some id) : slot q = tag :=
  (bucket_inverse parsed).2.2.2 (q,id) (lookup_member hit)

end Tig.Query
