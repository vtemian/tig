import CandidateNames
import Pointed
import Fields

namespace Tig.StoreInput
open Probe Numbered

theorem same (x y : Bytes) : Packed.same (pack x) (pack y) = (x == y) := by
  rw [Packed.same_exact,unpack_pack,unpack_pack]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem spelling (x y : String) : (utf8 x == utf8 y) = (x == y) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact ⟨fun h => utf8_injective h,congrArg _⟩)

theorem verify (key : String) (raw : Bytes) :
    match verified key raw with
    | .ok data => data = raw ∧ (utf8 key == utf8 (address raw)) = true ∧ key = address raw
    | .error e => (utf8 key == utf8 (address raw)) = false ∧ key ≠ address raw ∧
        e = "object digest mismatch" := by
  by_cases hit : address raw = key
  · rw [verified,if_pos hit]
    exact ⟨rfl,by rw [hit]; simp,hit.symm⟩
  · rw [verified,if_neg hit]
    exact ⟨by rw [spelling]; exact beq_eq_false_iff_ne.mpr (Ne.symm hit),Ne.symm hit,rfl⟩

theorem reuse (key : String) (prior raw : Bytes) (b : Batch) :
    match reserveFile (some prior) raw b key with
    | .ok after => after = b ∧ address prior = key ∧ Packed.same (pack prior) (pack raw) = true ∧
        prior = raw
    | .error e => (address prior ≠ key ∧ e = "object digest mismatch") ∨
        (address prior = key ∧ Packed.same (pack prior) (pack raw) = false ∧
          prior ≠ raw ∧ e = "object collision") := by
  rw [Probe.reuse]
  by_cases hit : address prior = key
  · rw [if_neg (show ¬ address prior ≠ key from fun h => h hit)]
    by_cases eq : prior = raw
    · rw [if_pos eq]
      exact ⟨rfl,hit,by simp [same,eq],eq⟩
    · rw [if_neg eq]
      exact .inr ⟨hit,by simp [same,eq],eq,rfl⟩
  · rw [if_pos hit]
    exact .inl ⟨hit,rfl⟩

variable {dir : UInt32} {b : Batch} {t : Trace} {key : String}

def leaf (key : String) :=
  if hexWord 64 key then some (utf8 key ++ [0]) else none

theorem path {seen} (probe : Probed dir b key t seen) :
    match leaf key with
    | none => hexWord 64 key = false ∧ t = [] ∧ seen = .error "invalid object ID"
    | some bytes => hexWord 64 key = true ∧ bytes = utf8 key ++ [0] ∧
        bytes.length = 65 ∧ (0 : UInt8) ∉ utf8 key := by
  by_cases valid : hexWord 64 key = true
  · rw [leaf,if_pos valid]
    exact ⟨valid,rfl,Probe.leaf valid⟩
  · rw [leaf,if_neg valid]
    cases probe <;> first | contradiction | exact ⟨by assumption,rfl,rfl⟩

theorem read {out} (run : Script.Runs ((loadObject b key).run dir) t out) :
    (∃ e, Fetched dir b key t (.error e) ∧ out = .error e) ∨
    ∃ raw, Fetched dir b key t (.ok raw) ∧
      ((address raw = key ∧ out = .ok raw) ∨
        (address raw ≠ key ∧ out = .error "object digest mismatch")) := by
  obtain ⟨seen,got,rfl⟩ := read_object run
  cases seen with
  | error e => exact .inl ⟨e,.inl got,rfl⟩
  | ok prior =>
    cases prior with
    | none => exact .inl ⟨_,.inr ⟨got,rfl⟩,rfl⟩
    | some raw =>
      refine .inr ⟨raw,got,?_⟩
      change (_ ∧ verified key raw = _) ∨ (_ ∧ verified key raw = _)
      by_cases good : address raw = key <;> simp [verified,good]

theorem intern (a : Dictionary) (k : Bytes) (miss : a.lookup k = none) :
    let i := (a.intern k).1
    let d := (a.intern k).2
    i = a.names.length ∧ d.names = a.names ++ [k] ∧ a.Keeps d ∧
      ∀ q, d.lookup q = if q = k then some a.names.length else a.lookup q := by
  have keep := (a.interned k).2.1
  refine ⟨?_,by simpa [miss] using (a.interned k).2.2,keep,?_⟩
  · unfold Dictionary.intern; split <;> first | rfl | grind
  · intro q
    unfold Dictionary.intern; split <;> first | rfl | grind

def name (d : Dictionary) (n : Nat) : Result Bytes :=
  match d.names[n]? with
  | none => .error "invalid token"
  | some k => .ok k

theorem outside {d : Dictionary} {n} (large : d.names.length ≤ n) :
    name d n = .error "invalid token" ∧ ∀ k, d.lookup k ≠ some n := by
  refine ⟨by simp [name,List.getElem?_eq_none large],?_⟩
  exact fun _ h => Nat.not_lt_of_ge large (Dictionary.bounded h)

theorem roundtrip (a : Dictionary) (k : Bytes) :
    name (a.intern k).2 (a.intern k).1 = .ok k := by
  have eq := ((a.intern k).2.faithful _ _).mp (a.interned k).1
  simp [name,eq]

-- Invert a single active reservation, including one whose host call
-- has not returned yet. It cannot be a pending-batch hit.
theorem staging {q raw} (h : Pointed dir (Tig.stage b raw) t q) :
    b.lookup (address raw) = none ∧ Loading dir (address raw) t q := by
  obtain ⟨r,cut⟩ := h
  obtain ⟨rest,_,full⟩ := cut.extension
  obtain ⟨_,probe,_⟩ := Probe.reserved full
  rw [List.append_assoc,List.singleton_append] at probe
  generalize eq : t ++ (q,r)::rest = calls at probe
  cases probe with
  | invalid | cached => simp at eq
  | missing _ _ miss _ | denied _ _ miss _ _ =>
    cases t with
    | nil => cases eq; exact ⟨miss,.file⟩
    | cons => simp at eq
  | opened _ _ _ _ miss good =>
    refine ⟨miss,?_⟩
    cases t with
    | nil => cases eq; exact .file
    | cons a t =>
      obtain ⟨rfl,first⟩ := List.cons.inj eq
      cases t with
      | nil => cases first; exact .read good
      | cons a t =>
        obtain ⟨rfl,second⟩ := List.cons.inj first
        cases t with
        | nil => cases second; exact .close good
        | cons => simp at second

def proposed (n : Nat) (used : Bool) (m : Permit.Layout) : Permit.Candidate :=
  ⟨n,n,if used then n else 0,n,m.kind,m.tag,m.edges⟩

theorem prepared {after} (m : Permit.Layout)
    (run : Script.Runs ((Tig.stage b m.raw).run dir) t (.ok (key,after)))
    (d : Dictionary) (prior : List Permit.Candidate) :
    let x : Trial := ⟨b,m.raw,key,t,after⟩
    let n := (d.intern (utf8 key)).1
    let a := (d.intern (utf8 key)).2
    let row := proposed n x.reused m
    key = address m.raw ∧ d.Keeps a ∧ a.lookup (utf8 key) = some n ∧
      ((x.reused = true ∧ after = b ∧ Probed dir b key t (.ok (some m.raw))) ∨
       (x.reused = false ∧ after = (key,m.raw)::b ∧ Probed dir b key t (.ok none))) ∧
      (∀ later, a.Keeps later → Grant.keys (prior ++ [row]) =
        Grant.keys prior ++ [later.lookup (utf8 key)]) ∧
      (a.Seeded → row = Permit.ofTrial a x m) := by
  let x : Trial := ⟨b,m.raw,key,t,after⟩
  obtain ⟨hash,cases⟩ := Trial.proposed (dir := dir) (x := x) run
  obtain ⟨hit,keep,_⟩ := d.interned (utf8 key)
  refine ⟨hash,keep,hit,cases,?_,?_⟩
  · intro later grow
    simp [Grant.keys,proposed,grow _ _ hit]
  · intro seed
    have ne : key ≠ "" := by
      intro empty
      have valid := address_valid m.raw
      rw [← show key = address m.raw from hash,empty] at valid
      contradiction
    have assigned := (Dictionary.named seed key ne ⟨_,hit⟩).assigned.1
    have eq := Option.some.inj (hit.symm.trans assigned)
    change key = address m.raw at hash
    simp only [proposed,Permit.ofTrial,eq,← hash]

end Tig.StoreInput
