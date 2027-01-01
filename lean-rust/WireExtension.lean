import WireFrame
import NamedAccess

namespace Tig.Numbered.WireFrame
open Correspondence WireIndex
variable {a b : Dictionary} {rs : List Entry} {r : Entry} {row : Row}
  {front : Bytes} {rows : List Row} {stamp : String} {dir : UInt32} {pending : Batch}
  {trace : Trace} {guard : Nat} {batch : List Permit.Candidate}

theorem permitted (ok : Permit.authorize rs r guard batch = 1) :
    decision rs r guard = 1 := by
  unfold Permit.authorize at ok
  split at ok
  · exact ok
  · contradiction

theorem inspected {id}
    (target : Access.Targeted b dir pending id trace (.ok (Log.target r))) :
    ∃ s, Probe.Decoded dir pending id readSnapshot trace (.ok s) ∧ r.kind = 3 ∧
      b.lookup (utf8 s.first) = some r.first ∧ b.lookup (utf8 s.second) = some r.second ∧
      r.width = s.tree.length := by
  generalize eq : Except.ok (Log.target r) = answer at target
  cases target with
  | failed => contradiction
  | read parsed first second =>
    simp [Log.target] at eq
    exact ⟨_,parsed,eq.1,eq.2.1.symm ▸ first,eq.2.2.1.symm ▸ second,eq.2.2.2⟩

theorem genesis_decoded : readSnapshot (snapshot {}) = .ok {} := by
  have blank := short_strings "" (by decide)
  exact snapshot_exact {} blank blank rfl (by simp [Ordered])

-- The read, rather than a collision assumption, forces the empty state.
theorem genesis_read {id} (seed : b.Seeded)
    (target : Access.Targeted b dir pending id trace (.ok (Log.target r)))
    (seq : r.seq = 1) (ok : Permit.authorize [] r guard batch = 1) :
    ∃ raw, Probe.Probed dir pending id trace (.ok (some raw)) ∧ address raw = id ∧
      readSnapshot raw = .ok {} := by
  obtain ⟨⟨x,y,z⟩,read,_,left,right,size⟩ := inspected target
  obtain ⟨raw,hit,hash,parse⟩ := read.success
  have step := permitted ok
  rw [Log.decision_eq] at step
  obtain ⟨_,_,fst,snd,width⟩ := Log.genesis (Log.accepted step).2.2.1 seq
  have ex : x = "" := utf8_injective ((WireCheck.equal left seed.1).mp fst)
  have ey : y = "" := utf8_injective ((WireCheck.equal right seed.1).mp snd)
  have ez : z = [] := List.length_eq_zero_iff.mp (size.symm.trans width)
  subst x y z
  exact ⟨_,hit,hash,parse⟩

theorem written_append (old : OpenPrefix front rows stamp a rs) (x : Row) :
    written (rows ++ [x]) = event x stamp :: written rows := by
  have matchStamp : lastSeal "" rows = stamp := utf8_injective (by
    simpa [written,Correspondence.last] using old.framed)
  simp [written,sequence,matchStamp]

def kept (front : Bytes) (row : Row) (stamp : String) :=
  front ++ (row.command ++ frame (row.seal stamp))

structure Extended (front : Bytes) (rows : List Row) (stamp : String)
    (a : Dictionary) (rs : List Entry) (b : Dictionary) (r : Entry) (row : Row)
    (dir : UInt32) (pending : Batch) (trace : Trace) : Prop where
  read : readLog (kept front row stamp ++ (frame "" ++ frame (row.seal stamp))) =
    .ok (rows ++ [row])
  tips : ∀ q, lastID q [] (written (rows ++ [row])).reverse =
    if q = utf8 row.name then utf8 row.next else lastID q [] (written rows).reverse
  opened : OpenPrefix (kept front row stamp) (rows ++ [row]) (row.seal stamp) b (r::rs)
  replay : Replayed a b (written (rows ++ [row])).reverse (utf8 (row.seal stamp))
    (r::rs) (utf8 (row.seal stamp)) ((r::rs).map Entry.next)
  current : lastID (utf8 row.name) [] (written rows).reverse = utf8 row.expected
  changed : utf8 row.expected ≠ utf8 row.next
  present : utf8 row.next ≠ []
  next : b.lookup (utf8 row.next) = some r.next
  observed : ∃ raw s, Probe.Probed dir pending row.next trace (.ok (some raw)) ∧
    address raw = row.next ∧ readSnapshot raw = .ok s ∧
    (utf8 row.expected ≠ [] → s.first = row.expected) ∧
    b.lookup (utf8 s.first) = some r.first ∧ b.lookup (utf8 s.second) = some r.second ∧
    r.kind = 3 ∧ r.width = s.tree.length

theorem extend (old : OpenPrefix front rows stamp a rs) (grow : a.Keeps b)
    (name : validRef row.name = true)
    (was : (row.expected.isEmpty || hexWord 64 row.expected) = true)
    (fields : Fields b (event row stamp) (written rows) r)
    (target : Access.Targeted b dir pending row.next trace (.ok (Log.target r)))
    (ok : Permit.authorize rs r guard batch = 1) :
    Extended front rows stamp a rs b r row dir pending trace := by
  obtain ⟨s,read,kind,left,right,width⟩ := inspected target
  obtain ⟨raw,hit,hash,parse⟩ := read.success
  have valid : row.valid = true := by
    have id : hexWord 64 row.next = true := hash ▸ address_valid raw
    simp only [Row.valid,name,id,was,Bool.true_and]
  obtain ⟨ready,loaded⟩ := LogCodec.appended old.ready valid
  have seed := old.seeded.grow grow
  have passed := permitted ok
  have opened : OpenPrefix (kept front row stamp) (rows ++ [row]) (row.seal stamp) b (r::rs) := by
    refine ⟨ready,seed,(Log.append old.passed passed).1,?_,?_⟩
    · rw [written_append old]
      exact .cons fields (lift_aligned grow old.aligned)
    · rw [written_append old]; rfl
  rw [Log.decision_eq] at passed
  obtain ⟨tip,_,eligible,_⟩ := Log.accepted passed
  obtain ⟨_,nonzero,diff,_⟩ := Log.snapshot eligible
  refine ⟨loaded,?_,opened,replayed opened grow (by simp),
    (WireCheck.equal (old.tips grow fields.name) fields.expected).mp tip,
    mt (WireCheck.equal fields.expected fields.next).mpr diff,
    mt (WireCheck.equal fields.next seed.1).mpr nonzero,fields.next,
    raw,s,hit,hash,parse,?_,left,right,kind,width⟩
  · intro q
    rw [written_append old,List.reverse_cons,after]
    rfl
  · intro present
    have nz := mt (WireCheck.equal fields.expected seed.1).mp present
    exact utf8_injective ((WireCheck.equal left fields.expected).mp (Log.update eligible nz).1)

-- Specialize to the exact proposal, the row numbered in Permit.checked
-- and the exchanges of the executable prepare action.
theorem prepared {p : Proposal} {g v}
    (run : Script.Runs ((prepare v pending row g).run dir) trace (.ok p))
    (old : OpenPrefix front (p.prior.rows.map Prod.fst)
      (lastSeal "" (p.prior.rows.map Prod.fst)) a rs)
    (grow : a.Keeps b)
    (was : (p.row.expected.isEmpty || hexWord 64 p.row.expected) = true)
    (fields : Permit.Fields b p rs r guard)
    (ok : Permit.authorize rs r guard batch = 1) :
    Extended front (p.prior.rows.map Prod.fst) (lastSeal "" (p.prior.rows.map Prod.fst))
      a rs b r p.row dir p.batch trace := by
  obtain ⟨name,files,cmd,_,_,got,hash,parse⟩ := Probe.target run
  subst row pending
  obtain ⟨ref,expected,next,left,right,kind,width,seq,previous,stored,computed,_⟩ := fields
  have success : Probe.Decoded dir p.batch p.row.next readSnapshot trace (.ok p.target) :=
    ⟨_,got,by simp [Bind.bind,Except.bind,Probe.inspected,verified,hash,parse]⟩
  apply extend old grow name was _ _ ok
  · exact ⟨ref,expected,next,by rw [WireCheck.length old.aligned,seq],
      by rw [old.framed]; exact previous,stored,computed⟩
  · rw [Log.target,kind,width]
    exact .read success left right

end Tig.Numbered.WireFrame
