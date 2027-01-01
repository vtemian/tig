import NumericReach

namespace Tig.Numbered.Ancestry

def both (l r : List Nat) (i : Nat) := l.contains i && r.contains i

def lower (l r : List Nat) (rs : List Entry) :=
  rs.flatMap fun e => if both l r e.next then [e.first,e.second] else []

def candidates (x y : Nat) (rs : List Entry) :=
  let l := reach [x] rs
  let r := reach [y] rs
  let below := lower l r rs
  (rs.map Entry.next).filter (fun i => both l r i && !below.contains i)

-- Duplicate publications do not disqualify an otherwise unique base.
def select (found : Nat) : List Nat → Nat
  | [] => found
  | i::ids => if found ≠ 0 ∧ found ≠ i then 0 else select i ids

def base (x y : Nat) (rs : List Entry) := select 0 (candidates x y rs)

variable {db : Nat → Log.Target} {rs : List Entry} {x y q : Nat}

theorem selection {ids : List Nat} (nz : q ≠ 0) (pos : ∀ i ∈ ids, i ≠ 0) (found : Nat) :
    select found ids = q ↔ (found = 0 ∨ found = q) ∧ (found = q ∨ q ∈ ids) ∧
      ∀ i ∈ ids, i = q := by
  induction ids generalizing found with
  | nil => simp [select]; exact Or.inr
  | cons i ids ih =>
    obtain ⟨ne,rest⟩ := List.forall_mem_cons.mp pos
    rw [select,List.forall_mem_cons,List.mem_cons]
    split
    · grind
    · rw [ih rest]
      grind

theorem rejected_zero (ok : audit rs = true) (mem : q ∈ candidates x y rs) :
    published q rs ≠ 0 := by
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  exact Log.found.mpr ⟨positive ok h,e,h,rfl⟩

theorem picked (ok : audit rs = true) (nz : q ≠ 0) :
    base x y rs = q ↔ q ∈ candidates x y rs ∧ ∀ i ∈ candidates x y rs, i = q := by
  have pos : ∀ i ∈ candidates x y rs, i ≠ 0 :=
    fun _ h => (Log.found.mp (rejected_zero ok h)).1
  simpa [base,Ne.symm nz] using selection nz pos 0

theorem unseen (ok : audit rs = true) (absent : published x rs = 0) : reach [x] rs = [x] := by
  induction rs with
  | nil => rfl
  | cons e rs ih =>
    have diff : e.next ≠ x := by
      intro eq
      subst x
      exact Log.found.mpr ⟨positive ok (.head _),e,.head _,rfl⟩ absent
    have old : published x rs = 0 := by simpa [published,Ne.symm diff] using absent
    change reach (advance [x] e) rs = [x]
    simpa [advance,diff] using ih (Log.split_row ok).2 old

-- This consequence uses audit alone, without a target database.
theorem operands (ok : audit rs = true) (nz : base x y rs ≠ 0) :
    published x rs ≠ 0 ∧ published y rs ≠ 0 ∧ published (base x y rs) rs ≠ 0 := by
  have hit := ((picked ok nz).mp rfl).1
  have pub := rejected_zero ok hit
  have pair := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hit).2).1
  change both (reach [x] rs) (reach [y] rs) (base x y rs) = true at pair
  simp [both] at pair
  have input (i : Nat) (mem : base x y rs ∈ reach [i] rs) : published i rs ≠ 0 := by
    intro absent
    rw [unseen ok absent,List.mem_singleton] at mem
    exact pub (mem.symm ▸ absent)
  exact ⟨input _ pair.1,input _ pair.2,pub⟩

theorem below_iff {l r} (nz : q ≠ 0) :
    q ∈ lower l r rs ↔ ∃ e ∈ rs, both l r e.next = true ∧ Edge (Log.target e) q := by
  rw [lower,List.mem_flatMap]
  apply exists_congr
  intro e
  by_cases hit : both l r e.next = true <;> simp [hit,Edge,Log.target,nz]

def Strict (db : Nat → Log.Target) (i q : Nat) :=
  ∃ p, Path db i p ∧ Edge (db p) q

def Maximal (db : Nat → Log.Target) (x y q : Nat) :=
  Path db x q ∧ Path db y q ∧
    ∀ i, Path db x i → Path db y i → Strict db i q → False

def Unique (db : Nat → Log.Target) (x y q : Nat) :=
  Maximal db x y q ∧ ∀ i, Maximal db x y i → i = q

theorem common_iff (bound : Log.Bound db rs) (ok : audit rs = true)
    (left : published x rs ≠ 0) (right : published y rs ≠ 0) (nz : q ≠ 0) :
    both (reach [x] rs) (reach [y] rs) q = true ↔ Path db x q ∧ Path db y q := by
  simp only [both,Bool.and_eq_true,List.contains_iff_mem]
  exact ⟨fun h => ⟨reached bound ok nz h.1,reached bound ok nz h.2⟩,
    fun h => ⟨(exposed bound ok left h.1).2,(exposed bound ok right h.2).2⟩⟩

-- A strict path from a common ancestor ends with an edge out of a
-- published common child. Scanning the immediate parents suffices.
theorem candidate (bound : Log.Bound db rs) (ok : audit rs = true)
    (left : published x rs ≠ 0) (right : published y rs ≠ 0) :
    q ∈ candidates x y rs ↔ Maximal db x y q := by
  have bothPaths := fun {i} (nz : i ≠ 0) => common_iff bound ok left right nz
  constructor
  · intro hit
    have nz := (Log.found.mp (rejected_zero ok hit)).1
    have h := Bool.and_eq_true_iff.mp (List.mem_filter.mp hit).2
    obtain ⟨l,r⟩ := (bothPaths nz).mp h.1
    refine ⟨l,r,?_⟩
    rintro i a b ⟨child,path,link⟩
    have first := a.trans path
    obtain ⟨_,e,mem,eq⟩ := Log.found.mp (exposed bound ok left first).1
    subst child
    rw [bound _ mem] at link
    have inside := (below_iff nz).mpr
      ⟨e,mem,(bothPaths first.nonzero).mpr ⟨first,b.trans path⟩,link⟩
    have no := h.2
    rw [Bool.not_eq_true',Bool.eq_false_iff,Ne,List.contains_iff_mem] at no
    exact no inside
  · rintro ⟨l,r,maximal⟩
    obtain ⟨nz,e,mem,eq⟩ := Log.found.mp (exposed bound ok left l).1
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e,mem,eq⟩,
      Bool.and_eq_true_iff.mpr ⟨(bothPaths nz).mpr ⟨l,r⟩,?_⟩⟩
    rw [Bool.not_eq_true',Bool.eq_false_iff,Ne,List.contains_iff_mem]
    intro hit
    obtain ⟨child,h,common,edge⟩ := (below_iff nz).mp hit
    have valid := positive ok h
    obtain ⟨a,b⟩ := (bothPaths valid).mp common
    rw [← bound _ h] at edge
    exact maximal _ a b ⟨_,.self valid,edge⟩

theorem exact_base (bound : Log.Bound db rs) (ok : audit rs = true)
    (left : published x rs ≠ 0) (right : published y rs ≠ 0) (nz : q ≠ 0) :
    base x y rs = q ↔ Unique db x y q := by
  simp only [picked ok nz, candidate bound ok left right, Unique]

theorem refused (bound : Log.Bound db rs) (ok : audit rs = true)
    (left : published x rs ≠ 0) (right : published y rs ≠ 0)
    (none : base x y rs = 0) : ¬ Unique db x y q := by
  intro only
  have nz := only.1.1.nonzero
  exact nz (((exact_base bound ok left right nz).mpr only).symm.trans none)

end Tig.Numbered.Ancestry
