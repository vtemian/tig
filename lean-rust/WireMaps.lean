import Std.Data.TreeMap.Lemmas
import WireExtension
import References

namespace Tig.Numbered.WireMaps
open Correspondence WireIndex
variable {a b : Dictionary} {es : List WireEvent} {rs : List Entry}

abbrev Map := Std.TreeMap Bytes Bytes

-- Build from the oldest row forward, replacing an earlier name.
def index (key value : WireEvent → Bytes) : List WireEvent → Map
  | [] => ∅
  | e::tail => (index key value tail).insert (key e) (value e)

def refs (events : List WireEvent) := index WireEvent.name WireEvent.next events.reverse
def roots (events : List WireEvent) := index WireEvent.next (fun _ => []) events.reverse

theorem refs_sorted (events) :
    (refs events).toList.Pairwise (fun a b => compare a.1 b.1 = .lt) :=
  Std.TreeMap.ordered_keys_toList

theorem roots_sorted (events) :
    (roots events).toList.Pairwise (fun a b => compare a.1 b.1 = .lt) :=
  Std.TreeMap.ordered_keys_toList

theorem inserted (key value : WireEvent → Bytes) (e : WireEvent) tail q :
    (index key value (e::tail))[q]? =
      if q = key e then some (value e) else (index key value tail)[q]? := by
  have same : compare (key e) q = .eq ↔ q = key e :=
    ⟨fun h => (Std.LawfulEqOrd.eq_of_compare h).symm,fun h => by rw [h]; simp⟩
  simp only [index,Std.TreeMap.getElem?_insert,same]

theorem roots_complete (q : Bytes) (initial : Bool) (events) :
    (if q ∈ events.map WireEvent.next then true else initial) =
      if (roots events)[q]?.isSome then true else initial := by
  unfold roots
  suffices exactKeys : q ∈ events.reverse.map WireEvent.next ↔
      (index WireEvent.next (fun _ => []) events.reverse)[q]?.isSome = true by
    simp only [← exactKeys,List.map_reverse,List.mem_reverse]
  induction events.reverse with
  | nil => simp [index]
  | cons e rest ih =>
    rw [inserted]
    by_cases same : q = e.next <;> simp [same,ih]

theorem refs_latest (q initial : Bytes) (events : List WireEvent) :
    (refs events)[q]?.getD initial = lastID q initial events := by
  have aux (xs) :
      (index WireEvent.name WireEvent.next xs)[q]?.getD initial =
        lastID q initial xs.reverse := by
    induction xs with
    | nil => simp [index,lastID]
    | cons e xs ih =>
      rw [inserted,List.reverse_cons,after]
      split <;> first | exact ih | rfl
  simpa [refs] using aux events.reverse

-- Option equality, including absence, for the actual CLI view.
theorem view (v : View) (q : String) :
    (refs (sequence (v.rows.reverse.map Prod.fst)).reverse)[utf8 q]? =
      (v.refs.lookup q).map utf8 := by
  rw [Tig.refs_latest]
  unfold refs
  rw [List.reverse_reverse]
  change _ = (head q (Numbered.history v.rows.reverse)).map utf8
  generalize v.rows.reverse = bs
  induction bs with
  | nil => simp [sequence,index,Numbered.history,head]
  | cons b bs ih =>
    rw [List.map_cons,sequence,inserted,ih]
    have same : utf8 q = utf8 b.1.name ↔ b.1.name = q :=
      ⟨fun eq => (utf8_injective eq).symm,fun eq => eq ▸ rfl⟩
    simp [event,same,Numbered.history,head,bindEvent,Row.attach]
    split <;> rfl

theorem is_target {q id : Bytes} (hit : (refs es)[q]? = some id) : Listed id es := by
  unfold Listed refs at *
  rw [← List.mem_reverse,← List.map_reverse]
  generalize es.reverse = xs at hit ⊢
  induction xs with
  | nil => simp [index] at hit
  | cons e tail ih =>
    rw [inserted] at hit
    split at hit
    · cases hit; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hit)

theorem branch_source (seed : a.Seeded) (aligned : Correspondence.Aligned a es rs)
    (ok : audit rs = true) (present : (cursor rs).1 ≠ 0) (grow : a.Keeps b)
    {r : Entry} {name id : Bytes} {guard}
    (named : b.lookup name = some r.name) (expected : b.lookup [] = some r.expected)
    (next : b.lookup id = some r.next) (approved : Permit.authorize rs r guard [] = 1) :
    (refs es.reverse)[name]? = none ∧ Listed id es.reverse := by
  have step := WireFrame.permitted approved
  rw [Log.decision_eq] at step
  obtain ⟨tip,seq,eligible,_⟩ := Log.accepted step
  have absent := (WireCheck.equal expected (seed.grow grow).1).mpr rfl
  have later : r.seq ≠ 1 := by have := (Log.sealed seq).1; omega
  have publishedID : published r.next rs = r.next := Log.branch eligible later absent
  refine ⟨?_,recorded_in aligned grow next (by rw [publishedID]; exact (Log.snapshot eligible).2.1)⟩
  have empty := (WireCheck.equal (tip_after seed aligned grow named) (seed.grow grow).1).mp
    (tip.trans absent)
  rw [← refs_latest] at empty
  cases h : (refs es.reverse)[name]? with
  | none => rfl
  | some value =>
    obtain ⟨i,key,pub⟩ := known_id aligned ok (is_target h)
    rw [h] at empty
    have zero := (WireCheck.equal key seed.1).mpr empty
    exact False.elim ((Log.found.mp pub).1 zero)

end Tig.Numbered.WireMaps
