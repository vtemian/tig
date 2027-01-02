import WireCheck
import LogCodec

namespace Tig.Numbered.WireFrame
open Correspondence WireIndex
variable {a b : Dictionary} {es : List WireEvent} {rs : List Entry}

-- Reconstruct the chronological iterator, even when further input
-- is waiting after the consumed prefix.
theorem ordered (h : Correspondence.Aligned a es rs) (rest : List WireEvent) :
    RowFields a (es.reverse ++ rest) rest rs.reverse (prior es) := by
  induction h generalizing rest with
  | nil => exact .start
  | @cons e es r rs f old ih =>
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc]
    have seq := f.seq
    rw [WireCheck.length old] at seq
    exact .step r (ih (e::rest)) f.name f.expected f.next
      (by rw [List.length_reverse,seq]) f.previous f.stamp f.calculated

theorem consumed (h : Correspondence.Aligned a es rs) :
    RowFields a es.reverse [] rs.reverse (prior es) := by
  simpa using ordered h []

-- Every target is a coverage witness, including repeated use of
-- the same snapshot by a second branch.
theorem coverage (ok : audit rs = true) : Log.covered rs (rs.map Entry.next) = true := by
  have positive : ∀ r ∈ rs, r.next ≠ 0 := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      obtain ⟨step,past⟩ := Log.split_row ok
      exact List.forall_mem_cons.mpr ⟨(Log.snapshot (Log.accepted step).2.2.1).2.1,ih past⟩
  apply List.all_eq_true.mpr
  intro i mem
  obtain ⟨r,hit,rfl⟩ := List.mem_map.mp mem
  exact bne_iff_ne.mpr (Log.found.mpr ⟨positive r hit,r,hit,rfl⟩)

def written (rows : List Row) := sequence rows.reverse

structure OpenPrefix (front : Bytes) (rows : List Row) (stamp : String)
    (a : Dictionary) (rs : List Entry) : Prop where
  ready : LogCodec.Ready front rows stamp
  seeded : a.Seeded
  passed : audit rs = true
  aligned : Correspondence.Aligned a (written rows) rs
  framed : prior (written rows) = utf8 stamp

theorem fresh (seed : a.Seeded) : OpenPrefix magic [] "" a [] :=
  ⟨LogCodec.initial,seed,rfl,.nil,rfl⟩

theorem OpenPrefix.tips {front rows stamp} (old : OpenPrefix front rows stamp a rs)
    (keep : a.Keeps b) {q n} (named : b.lookup q = some n) :
    b.lookup (lastID q [] (written rows).reverse) = some (latest n rs) :=
  tip_after old.seeded old.aligned keep named

theorem OpenPrefix.forward {front rows stamp} (old : OpenPrefix front rows stamp a rs) :
    RowFields a (written rows).reverse [] rs.reverse (utf8 stamp) :=
  old.framed ▸ consumed old.aligned

-- Replayed retains the actual ordered rows and the supplied recovery
-- IDs. The independently supplied footer is checked against the cursor.
structure Replayed (source a : Dictionary) (events : List WireEvent) (footer : Bytes)
    (rs : List Entry) (stamp : Bytes) (ids : List Nat) : Prop where
  grew : source.Keeps a
  fields : RowFields a events [] rs.reverse stamp
  checked : ∃ n, a.lookup footer = some n ∧ Log.recover (rs.reverse.length,n) rs ids = true

theorem open_prefix {source data rows stamp ids}
    (read : readLog data = .ok rows) (seed : a.Seeded)
    (loaded : Replayed source a (written rows).reverse
      (utf8 (lastSeal "" rows)) rs (utf8 stamp) ids) :
    OpenPrefix (magic ++ prefixRows "" rows) rows stamp a rs := by
  obtain ⟨n,key,good⟩ := loaded.checked
  have eq := seal_agrees seed loaded.fields key (by rw [List.reverse_reverse]; exact good)
  have same := utf8_injective eq
  subst stamp
  refine ⟨(LogCodec.recognized read).1,seed,(Log.checked.mp good).1,?_,?_⟩
  · simpa using Correspondence.complete loaded.fields
  · simp [written,Correspondence.last]

theorem replayed {source front rows stamp} (old : OpenPrefix front rows stamp a rs)
    (grow : source.Keeps a) (nonempty : rs ≠ []) :
    Replayed source a (written rows).reverse (utf8 stamp) rs (utf8 stamp) (rs.map Entry.next) := by
  have found := WireCheck.prior_lookup old.seeded old.aligned
  rw [old.framed] at found
  refine ⟨grow,old.forward,_,found,Log.checked.mpr ⟨old.passed,coverage old.passed,?_,?_⟩⟩
  · rw [List.length_reverse,← Log.sequence old.passed]
  · simp [nonempty]

-- A real, successfully opened log already carries all five facts.
theorem actual (seed : a.Seeded) {v : View} {data}
    (read : readLog data = .ok (v.rows.map Prod.fst)) (all : a.Covers v.rows.reverse) :
    let rows := v.rows.map Prod.fst
    OpenPrefix (magic ++ prefixRows "" rows) rows (lastSeal "" rows)
      a (entries (a.index seed) v.rows.reverse) := by
  refine ⟨(LogCodec.recognized read).1,seed,?_,?_,?_⟩
  · rw [audit_exact]
    exact v.checked
  · rw [written,← List.map_reverse]
    exact Correspondence.actual seed all
  · simp [written,Correspondence.last]

end Tig.Numbered.WireFrame
