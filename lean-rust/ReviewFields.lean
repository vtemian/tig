import WireExtension

namespace Tig.Numbered.ReviewFields
open Correspondence Dictionary

variable {a : Dictionary} {dir : UInt32} {pending : Batch} {t : Trace}
  {v : View} {row : Row} {s : Snapshot} {g : Option String}

-- The low-level check accepts even an unseeded initial table and an
-- arbitrary supplied stamp. Intern the two parent fields at the target
-- read, then the prior seal, both stamp fields and the guard.
def raw (a : Dictionary) (name was next prior stamp required : Bytes) (s : Snapshot)
    (rs : List Entry) (batch : List Permit.Candidate) :=
  let keys := [name,was,next,utf8 s.first,utf8 s.second,prior,stamp,stamp,required]
  let b := a.extend keys
  let get := fun x => (b.lookup x).getD 0
  let e : Entry := ⟨get name,get was,get next,3,get (utf8 s.first),get (utf8 s.second),
    s.tree.length,rs.length + 1,get prior,get stamp,get stamp⟩
  (b,e,get required,Permit.authorize rs e (get required) batch)

theorem checked (read : Probe.Decoded dir pending row.next readSnapshot t (.ok s))
    (a : Dictionary) (prior stamp required : Bytes) (rs : List Entry)
    (batch : List Permit.Candidate) :
    let (b,e,n,code) := raw a (utf8 row.name) (utf8 row.expected) (utf8 row.next)
      prior stamp required s rs batch
    a.Keeps b ∧ Access.Targeted b dir pending row.next t (.ok (Log.target e)) ∧
    b.lookup (utf8 row.name) = some e.name ∧ b.lookup (utf8 row.expected) = some e.expected ∧
    b.lookup (utf8 row.next) = some e.next ∧ e.seq = rs.length + 1 ∧
    b.lookup prior = some e.previous ∧ b.lookup stamp = some e.stamp ∧
    b.lookup stamp = some e.calculated ∧ b.lookup required = some n ∧
    Permit.authorize rs e n batch = code := by
  let keys := [utf8 row.name,utf8 row.expected,utf8 row.next,utf8 s.first,utf8 s.second,
    prior,stamp,stamp,required]
  obtain ⟨keep,assigned⟩ := a.extended keys
  have found (k) (mem : k ∈ keys) :
      (a.extend keys).lookup k = some (((a.extend keys).lookup k).getD 0) := by
    obtain ⟨_,hit⟩ := assigned k mem
    rw [hit]; rfl
  refine ⟨keep,Access.Targeted.read read (found (utf8 s.first) ?_) (found (utf8 s.second) ?_),
    found (utf8 row.name) ?_,found (utf8 row.expected) ?_,found (utf8 row.next) ?_,rfl,
    found prior ?_,found stamp ?_,found stamp ?_,found required ?_,rfl⟩ <;> simp [keys]

-- Include a rejected candidate without needing a successful publication
-- or a file image in which the new view can already be reopened.
theorem extend (seed : a.Seeded) (covered : a.Covers v.rows.reverse)
    (ref : validRef row.name = true)
    (read : Probe.Decoded dir pending row.next readSnapshot t (.ok s))
    (guard : g ≠ some "") :
    ∃ b : Dictionary, a.Keeps b ∧ b.Covers ((row,s)::v.rows.reverse) ∧
      ∀ key ∈ g.toList, b.Named key := by
  let bs := (row,s)::v.rows.reverse
  let keys := (symbols bs ++ g.toList).map utf8
  obtain ⟨keep,assigned⟩ := a.extended keys
  have good := seed.grow keep
  have absent (name : String) : "" ∉ (if name.isEmpty then none else some name).toList := by
    split
    · simp
    · next ne => simp; rintro rfl; contradiction
  have name : "" ≠ row.name := by
    intro eq
    simp [validRef,← eq,show "".isEmpty = true from rfl] at ref
  have key : "" ≠ row.next := by
    obtain ⟨raw,_,hash,_⟩ := read.success
    intro eq
    have len := address_length raw
    rw [hash,← eq] at len
    contradiction
  have stamp (prior) : "" ≠ row.seal prior := by
    intro eq
    have len : (row.seal prior).length = 64 := address_length _
    rw [← eq] at len
    contradiction
  have old : "" ∉ symbols v.rows.reverse := by
    intro inside
    obtain ⟨_,bad⟩ := covered "" inside
    exact Nat.succ_ne_zero _ (Option.some.inj (bad.symm.trans seed.1))
  have no : "" ∉ symbols bs := by
    simp [bs,symbols,bindEvent,Row.attach,name,key,stamp,absent,old]
  refine ⟨_,keep,fun x mem => named good x (fun eq => no (eq ▸ mem)) ?_,?_⟩
  · exact assigned _ (List.mem_map_of_mem (List.mem_append_left _ mem))
  · intro x mem
    have ne : x ≠ "" := by
      rintro rfl
      cases g with
      | none => contradiction
      | some x => simp at mem; exact guard (congrArg some mem.symm)
    exact named good x ne (assigned _ (List.mem_map_of_mem (List.mem_append_right _ mem)))

def stamped (i : Index) (v : View) (row : Row) (s : Snapshot) :=
  number i (entries i v.rows.reverse) (row.attach s) s.tree.length
    (row.seal (lastSeal "" (v.rows.map Prod.fst)))

def Form (dir : UInt32) (pending : Batch) (t : Trace) (v : View) (row : Row)
    (g : Option String) (b : Dictionary) (rs : List Entry) (e : Entry) (required : Nat) :=
  let prior := lastSeal "" (v.rows.map Prod.fst)
  let es := sequence (v.rows.reverse.map Prod.fst)
  Access.Targeted b dir pending row.next t (.ok (Log.target e)) ∧
  Fields b (event row prior) es e ∧ b.lookup (utf8 (g.getD "")) = some required ∧
  e.seq = rs.length + 1 ∧ Disk.digest b.sealOf e = e.calculated

theorem form (seed : a.Seeded) (covered : a.Covers ((row,s)::v.rows.reverse))
    (namedGuard : ∀ key ∈ g.toList, a.Named key)
    (read : Probe.Decoded dir pending row.next readSnapshot t (.ok s)) :
    let i := a.index seed
    Form dir pending t v row g a (entries i v.rows.reverse) (stamped i v row s) (token i g) := by
  have aligned := actual seed covered
  rw [List.map_cons,sequence,entries] at aligned
  cases aligned with
  | cons fields tail =>
    rw [← List.map_reverse,List.reverse_reverse] at fields
    have prev : a.Covers v.rows.reverse := fun x h => covered x (by simp [symbols,h])
    refine ⟨?_,fields,?_,congrArg Nat.succ (Permit.frame seed prev).1,?_⟩
    · apply Access.Targeted.read read
      · exact optional seed _ fun x h => covered x (by simp [symbols,bindEvent,Row.attach,h])
      · exact optional seed _ fun x h => covered x (by simp [symbols,bindEvent,Row.attach,h])
    · cases g with
      | none => exact seed.1
      | some x => exact (namedGuard x (by simp)).assigned.1
    · have digest := (sealed_row seed covered).1
      rw [List.reverse_reverse] at digest
      exact digest

def Numbered (dir : UInt32) (pending : Batch) (t : Trace) (v : View) (row : Row)
    (g : Option String) (s : Snapshot) :=
  ∀ (a : Dictionary) (seed : a.Seeded), a.Covers v.rows.reverse →
    let rs := entries (a.index seed) v.rows.reverse
    ∃ (b : Dictionary) (next : b.Seeded),
      let i := b.index next
      let e := stamped i v row s
      let required := token i g
      a.Keeps b ∧ b.Covers ((row,s)::v.rows.reverse) ∧
      Form dir pending t v row g b rs e required ∧
      audit rs = true ∧
      decision rs e required = status v.log (row.attach s) g ∧
      ∀ batch : List Permit.Candidate, batch.all (Permit.permitted e.next) = true →
        Permit.authorize rs e required batch = status v.log (row.attach s) g

theorem numbered (ref : validRef row.name = true)
    (read : Probe.Decoded dir pending row.next readSnapshot t (.ok s))
    (guard : g ≠ some "") : Numbered dir pending t v row g s := by
  intro a seed covered rs
  obtain ⟨b,keep,all,namedGuard⟩ := extend seed covered ref read guard
  have next := seed.grow keep
  have kept : rs = entries (b.index next) v.rows.reverse := entries_kept seed keep covered
  refine ⟨b,next,keep,all,by rw [kept]; exact form next all namedGuard read,?_,?_,?_⟩
  · rw [kept,audit_exact]; exact v.checked
  · rw [kept]; exact decision_exact _ _ (row,s) _ _
  · intro batch allowed
    rw [Permit.authorize,if_pos allowed,kept]
    exact decision_exact _ _ (row,s) _ _

end Tig.Numbered.ReviewFields
