import Correspondence
import RefReplay

namespace Tig.Numbered.WireIndex
open Correspondence

variable {a b : Dictionary} {es : List WireEvent} {rs : List Entry} {q : Bytes}

theorem empty_index (key i) : Dictionary.empty.lookup key = some i ↔
    Dictionary.empty.names[i]? = some key := Dictionary.empty.faithful key i

theorem token_roundtrip (a : Dictionary) (key : Bytes) :
    (a.intern key).2.names[(a.intern key).1]? = some key :=
  ((a.intern key).2.faithful _ _).mp (a.interned key).1

theorem seeded_after (seed : a.Seeded) (grow : a.Keeps b) : b.Seeded := seed.grow grow

theorem lift_rows {rest last} (grow : a.Keeps b) (h : RowFields a es rest rs last) :
    RowFields b es rest rs last := by
  induction h with
  | start => exact .start
  | step r _ name was next seq prev stamp digest ih =>
    exact .step r ih (grow _ _ name) (grow _ _ was) (grow _ _ next) seq
      (grow _ _ prev) (grow _ _ stamp) (grow _ _ digest)

theorem lift_aligned (grow : a.Keeps b) (h : Correspondence.Aligned a es rs) : Correspondence.Aligned b es rs := by
  induction h with
  | nil => exact .nil
  | cons p _ ih =>
    exact .cons ⟨grow _ _ p.name,grow _ _ p.expected,grow _ _ p.next,p.seq,
      grow _ _ p.previous,grow _ _ p.stamp,grow _ _ p.calculated⟩ ih

-- Queries are in wire order, while aligned rows are newest first.
def lastID (q initial : Bytes) (events : List WireEvent) :=
  events.foldl (fun x e => if q = e.name then e.next else x) initial

theorem after (q initial es) (e : WireEvent) :
    lastID q initial (es ++ [e]) = if q = e.name then e.next else lastID q initial es := by
  simp [lastID]

def refID (a : Dictionary) (rs : List Entry) (q : Bytes) :=
  ((a.lookup q).map fun i => latest i rs).getD 0

theorem ref_step {r : Entry} {e : WireEvent} (named : a.lookup e.name = some r.name) (q rs) :
    refID a (r::rs) q = if q = e.name then r.next else refID a rs q := by
  by_cases eq : q = e.name
  · simp [eq,refID,named,latest]
  · have ne : a.lookup q ≠ some r.name := fun h => eq (Dictionary.unique_token h named)
    cases hit : a.lookup q with
    | none => simp [refID,hit,eq]
    | some i =>
      have diff : i ≠ r.name := by rintro rfl; contradiction
      simp [refID,hit,eq,latest,diff]

theorem replay_head (seed : a.Seeded) (h : Correspondence.Aligned a es rs) (q) :
    a.lookup (lastID q [] es.reverse) = some (refID a rs q) := by
  induction h with
  | nil =>
    cases hit : a.lookup q <;> simp [refID,hit,lastID,seed.1,latest]
  | @cons e es r rs p _ ih =>
    rw [List.reverse_cons,after,ref_step (e := e) (r := r) p.name]
    split
    · exact p.next
    · exact ih

theorem tip_after (seed : a.Seeded) (h : Correspondence.Aligned a es rs) (grow : a.Keeps b)
    {i} (hit : b.lookup q = some i) :
    b.lookup (lastID q [] es.reverse) = some (latest i rs) := by
  simpa [refID,hit] using replay_head (seed.grow grow) (lift_aligned grow h) q

theorem seal_agrees {last tail footer ids} (seed : a.Seeded)
    (fields : RowFields a es [] rs last) (named : a.lookup tail = some footer)
    (good : Log.recover (rs.length,footer) rs.reverse ids = true) : last = tail := by
  obtain ⟨used,eq,stamp,_,all⟩ := align fields
  have found : a.lookup (prior used) = some (cursor rs.reverse).2 := by
    generalize rs.reverse = out at all ⊢
    cases all with
    | nil => exact seed.1
    | cons h => exact h.stamp
  rw [stamp,(Log.checked.mp good).2.2.1] at found
  exact Dictionary.unique_token found named

-- Publication as a byte query. Include every row, not just tips.
def Listed (id : Bytes) (events : List WireEvent) := id ∈ events.map WireEvent.next

theorem occurs (h : Correspondence.Aligned a es rs) (id : Bytes) :
    Listed id es.reverse ↔ ∃ i, a.lookup id = some i ∧ i ∈ rs.map Entry.next := by
  simp only [Listed,List.map_reverse,List.mem_reverse]
  induction h with
  | nil => simp
  | cons p _ ih =>
    simp only [List.map_cons,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨i,key,mem⟩)
      · exact ⟨_,p.next,.inl rfl⟩
      · exact ⟨i,key,.inr mem⟩
    · rintro ⟨i,key,rfl | mem⟩
      · exact .inl (Dictionary.unique_token key p.next)
      · exact .inr ⟨_,key,mem⟩

theorem replay_root (h : Correspondence.Aligned a es rs) {i} (mem : i ∈ rs.map Entry.next) :
    ∃ id, a.lookup id = some i ∧ Listed id es.reverse := by
  suffices ∃ id, a.lookup id = some i by
    obtain ⟨id,key⟩ := this
    exact ⟨id,key,(occurs h id).mpr ⟨_,key,mem⟩⟩
  induction h with
  | nil => contradiction
  | cons p _ ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_,p.next⟩
    · exact ih m

theorem recorded_in (h : Correspondence.Aligned a es rs) (grow : a.Keeps b) {i}
    (hit : b.lookup q = some i) (present : published i rs ≠ 0) : Listed q es.reverse :=
  (occurs (lift_aligned grow h) q).mpr ⟨i,hit,List.mem_map.mpr (Log.found.mp present).2⟩

theorem known_id (h : Correspondence.Aligned a es rs) (ok : audit rs = true) (mem : Listed q es.reverse) :
    ∃ i, a.lookup q = some i ∧ published i rs ≠ 0 := by
  obtain ⟨i,hit,inside⟩ := (occurs h q).mp mem
  refine ⟨i,hit,Log.found.mpr ⟨?_,List.mem_map.mp inside⟩⟩
  clear h hit
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨step,past⟩ := Log.split_row ok
    rcases List.mem_cons.mp inside with rfl | earlier
    · exact (Log.snapshot (Log.accepted step).2.2.1).2.1
    · exact ih past earlier

-- Specialize to the actual numbered journal. Keep the byte query
-- arbitrary, including spellings never interned by the opener.
theorem actual_head (seed : a.Seeded) {bs} (all : a.Covers bs) (q : Bytes) :
    a.lookup (lastID q [] (sequence (bs.map Prod.fst)).reverse) =
      some (refID a (entries (a.index seed) bs) q) :=
  replay_head seed (actual seed all) q

end Tig.Numbered.WireIndex
