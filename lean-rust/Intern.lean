import Numbered
import Admission

namespace Tig.Numbered

-- Extensional form of the dictionary in specs/Lib.antt. The finite
-- reverse table and forward lookup must agree in both directions.
structure Dictionary where
  names : List Bytes
  lookup : Bytes → Option Nat
  faithful : ∀ key i, lookup key = some i ↔ names[i]? = some key

namespace Dictionary

def Keeps (a b : Dictionary) := ∀ key i, a.lookup key = some i → b.lookup key = some i

def Seeded (a : Dictionary) := a.lookup [] = some 0 ∧ a.lookup (utf8 "main") = some 1

def empty : Dictionary where
  names := []
  lookup _ := none
  faithful := by simp

theorem unique_token {a : Dictionary} {x y i}
    (hx : a.lookup x = some i) (hy : a.lookup y = some i) : x = y :=
  Option.some.inj (((a.faithful _ _).mp hx).symm.trans ((a.faithful _ _).mp hy))

theorem bounded {a : Dictionary} {x i} (hx : a.lookup x = some i) : i < a.names.length := by
  apply Nat.lt_of_not_ge
  intro h
  have found := (a.faithful _ _).mp hx
  rw [List.getElem?_eq_none (by omega)] at found
  contradiction

private def append (a : Dictionary) (key : Bytes) (miss : a.lookup key = none) : Dictionary where
  names := a.names ++ [key]
  lookup q := if q = key then some a.names.length else a.lookup q
  faithful := by
    intro q i
    by_cases small : i < a.names.length
    · rw [List.getElem?_append_left small,← a.faithful]
      split
      · next same => simp [same,miss,show a.names.length ≠ i by omega]
      · rfl
    · rw [List.getElem?_append_right (by omega)]
      have absent : a.lookup q ≠ some i := fun hit => small (bounded hit)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt small) with rfl | past
      · by_cases eq : q = key <;> simp [eq,absent,Ne.symm]
      · rw [List.getElem?_eq_none (by simp; omega)]
        split <;> simp [absent,show a.names.length ≠ i by omega]

def intern (a : Dictionary) (key : Bytes) : Nat × Dictionary :=
  match found : a.lookup key with
  | some i => (i,a)
  | none => (a.names.length,append a key found)

theorem interned (a : Dictionary) (key : Bytes) :
    let i := (a.intern key).1
    let b := (a.intern key).2
    b.lookup key = some i ∧ a.Keeps b ∧
      b.names = (if (a.lookup key).isSome then a.names else a.names ++ [key]) := by
  unfold intern
  split
  · next hit => exact ⟨hit,fun _ _ h => h,by simp [hit]⟩
  · next miss =>
    refine ⟨by simp [append],?_,by simp [append,miss]⟩
    intro q i h
    have ne : q ≠ key := by rintro rfl; rw [miss] at h; contradiction
    simp [append,ne,h]

def initial := ((empty.intern []).2.intern (utf8 "main")).2

theorem initial_seeded : initial.Seeded := by unfold Seeded; decide

theorem Seeded.grow {a b} (ha : Seeded a) (kept : Keeps a b) : b.Seeded :=
  ⟨kept _ _ ha.1,kept _ _ ha.2⟩

-- Extend the finite positive assignments to Numbered.Index. Values
-- outside the dictionary are placed above its length, so they cannot
-- alias a real token. The extension is never used for a covered row.
def code (a : Dictionary) (s : String) : Nat :=
  match a.lookup (utf8 s) with
  | some (n+1) => n+1
  | _ => a.names.length + (exampleIndex 0).id s

private theorem code_cases (a : Dictionary) (s : String) :
    (a.lookup (utf8 s) = some (a.code s) ∧ a.code s < a.names.length ∧ 0 < a.code s) ∨
    (a.code s = a.names.length + (exampleIndex 0).id s ∧ a.names.length < a.code s) := by
  have pos := (exampleIndex 0).positive s
  unfold code
  split
  · next found => exact .inl ⟨found,bounded found,by omega⟩
  · exact .inr ⟨rfl,by omega⟩

def index (a : Dictionary) (seed : a.Seeded) : Index where
  id := a.code
  positive := by intro s; have := a.code_cases s; omega
  main := by simp [code,seed.2]
  unique := by
    intro s t eq
    change a.code s = a.code t at eq
    rcases a.code_cases s with ⟨x,_,_⟩ | ⟨x,_⟩ <;>
      rcases a.code_cases t with ⟨y,_,_⟩ | ⟨y,_⟩
    · exact utf8_injective (unique_token (x.trans (congrArg some eq)) y)
    · omega
    · omega
    · exact (exampleIndex 0).unique (by omega)

def Named (a : Dictionary) (s : String) := ∃ i, a.lookup (utf8 s) = some (i+1)

theorem named {a : Dictionary} (seed : a.Seeded) (s : String) (nonempty : s ≠ "")
    (found : ∃ i, a.lookup (utf8 s) = some i) : a.Named s := by
  obtain ⟨_ | n,h⟩ := found
  · exact False.elim (nonempty (utf8_injective (unique_token h seed.1)))
  · exact ⟨n,h⟩

theorem stable {a b : Dictionary} (keep : Keeps a b) {s} (mem : a.Named s) :
    a.code s = b.code s := by
  obtain ⟨i,found⟩ := mem
  simp [code,found,keep _ _ found]

def extend (a : Dictionary) : List Bytes → Dictionary
  | [] => a
  | k::ks => extend (a.intern k).2 ks

theorem extended (a : Dictionary) (keys : List Bytes) :
    a.Keeps (extend a keys) ∧ ∀ x ∈ keys, ∃ i, (extend a keys).lookup x = some i := by
  induction keys generalizing a with
  | nil => exact ⟨fun _ _ h => h,by simp⟩
  | cons k ks ih =>
    obtain ⟨added,keep,_⟩ := interned a k
    obtain ⟨later,rest⟩ := ih (a.intern k).2
    refine ⟨fun q i h => later q i (keep q i h),?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,later _ _ added⟩
    · exact rest x tail

-- The numeric fields of each attached event, including its calculated
-- seal. Absent IDs are represented by zero and need no positive entry.
def symbols : List BoundRow → List String
  | [] => []
  | b::bs =>
    let e := bindEvent b
    e.name :: e.next :: b.1.seal (lastSeal "" (bs.reverse.map Prod.fst)) ::
      (e.expected.toList ++ e.first.toList ++ e.second.toList ++ symbols bs)

def Covers (a : Dictionary) (bs : List BoundRow) :=
  ∀ s ∈ symbols bs, a.Named s

theorem covered (a : Dictionary) (seed : a.Seeded) (bs : List BoundRow)
    (ok : ∀ s ∈ symbols bs, s ≠ "") :
    let b := a.extend ((symbols bs).map utf8)
    b.Seeded ∧ a.Keeps b ∧ b.Covers bs := by
  obtain ⟨keep,all⟩ := extended a ((symbols bs).map utf8)
  have both := seed.grow keep
  exact ⟨both,keep,fun s h => named both s (ok s h) (all _ (List.mem_map_of_mem h))⟩

theorem Named.assigned {a : Dictionary} {s : String} (mem : a.Named s) :
    a.lookup (utf8 s) = some (a.code s) ∧ a.names[a.code s]? = some (utf8 s) ∧
      a.code s < a.names.length := by
  obtain ⟨i,found⟩ := mem
  have eq : a.code s = i+1 := by simp [code,found]
  rw [eq]
  exact ⟨found,(a.faithful _ _).mp found,bounded found⟩

theorem assigned {a : Dictionary} {bs} (all : a.Covers bs) (s : String) (mem : s ∈ symbols bs) :
    a.lookup (utf8 s) = some (a.code s) ∧ a.names[a.code s]? = some (utf8 s) ∧
      a.code s < a.names.length := (all s mem).assigned

-- No row can change its numbers after new names, IDs or seals are interned.
theorem entries_kept {a b : Dictionary} (seed : a.Seeded) (keep : a.Keeps b)
    {bs} (all : a.Covers bs) :
    entries (a.index seed) bs = entries (b.index (seed.grow keep)) bs := by
  have optional (x : Option String) (h : ∀ s ∈ x.toList, a.Named s) :
      token (a.index seed) x = token (b.index (seed.grow keep)) x := by
    cases x with
    | none => rfl
    | some s => exact stable keep (h s (by simp))
  induction bs with
  | nil => rfl
  | cons p ps ih =>
    have tail : a.Covers ps := fun s h => all s (by simp [symbols,h])
    have h := ih tail
    let e := bindEvent p
    let stamp := p.1.seal (lastSeal "" (ps.reverse.map Prod.fst))
    have name := stable keep (all e.name (by simp [symbols,e]))
    have next := stable keep (all e.next (by simp [symbols,e]))
    have digest := stable keep (all stamp (by simp [symbols,stamp]))
    have expected := optional e.expected (fun s hs => all s (by
      simp only [symbols,e,List.mem_cons,List.mem_append] at hs ⊢
      grind))
    have first := optional e.first (fun s hs => all s (by
      simp only [symbols,e,List.mem_cons,List.mem_append] at hs ⊢
      grind))
    have second := optional e.second (fun s hs => all s (by
      simp only [symbols,e,List.mem_cons,List.mem_append] at hs ⊢
      grind))
    rw [entries,entries,h]
    change number _ _ e _ stamp :: _ = number _ _ e _ stamp :: _
    simp only [number,expected,first,second]
    simp only [index,name,next,digest]

private theorem nonempty (bs : List BoundRow) (valid : ∀ b ∈ bs, b.1.valid = true) :
    ∀ s ∈ symbols bs, s ≠ "" := by
  have present (s : String) : "" ∉ (if s.isEmpty then none else some s).toList := by
    split
    · simp
    · next ne => simp; rintro rfl; contradiction
  induction bs with
  | nil => simp [symbols]
  | cons p ps ih =>
    have h := valid p (by simp)
    simp only [Row.valid,validRef,hexWord,Bool.and_eq_true,beq_iff_eq] at h
    have name : "" ≠ p.1.name := by intro eq; rw [← eq] at h; simp [show "".isEmpty = true from rfl] at h
    have next : "" ≠ p.1.next := by intro eq; rw [← eq] at h; simp at h
    have stamp (prior) : "" ≠ p.1.seal prior := by
      intro eq
      have len : (p.1.seal prior).length = 64 := address_length _
      rw [← eq] at len
      contradiction
    have rest : "" ∉ symbols ps := fun mem =>
      ih (fun q hq => valid q (List.mem_cons_of_mem _ hq)) "" mem rfl
    rintro s mem rfl
    simp [symbols,bindEvent,Row.attach,name,next,stamp,present,rest] at mem

-- Instantiate the numeric audit on the very rows obtained by openView.
-- Every symbol has a finite lookup, and a later extension leaves the
-- entire list of entries unchanged, including cursor and seal fields.
theorem opened {f v} (read : Probe.inspect f openView = .ok v)
    (a : Dictionary) (seed : a.Seeded) :
    let rs := v.rows.reverse
    let d := a.extend ((symbols rs).map utf8)
    ∃ good : d.Seeded, a.Keeps d ∧ d.Covers rs ∧
      audit (entries (d.index good) rs) = true ∧
      ∀ b (later : d.Keeps b), entries (d.index good) rs = entries (b.index (good.grow later)) rs := by
  obtain ⟨_,_,decoded,_⟩ := open_iff.mp read
  have valid (p) (mem : p ∈ v.rows.reverse) : p.1.valid = true :=
    decoded_rows decoded _ (List.mem_map_of_mem (List.mem_reverse.mp mem))
  obtain ⟨good,old,all⟩ := covered a seed _ (nonempty _ valid)
  refine ⟨good,old,all,?_,fun _ later => entries_kept good later all⟩
  rw [audit_exact]
  exact v.checked

#guard show Bool from Id.run do
  let (i,a) := initial.intern (utf8 "feature")
  let (j,b) := a.intern (utf8 "feature")
  return i == 2 && j == i && b.names.length == 3 &&
    b.lookup [] == some 0 && b.lookup (utf8 "main") == some 1

end Dictionary
end Tig.Numbered
