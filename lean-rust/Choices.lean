import ThreeWay
import PathEffects

namespace Tig.Choices

-- The numeric reference checks the base first. Its file wrapper and the
-- executable check agreement first, so identical edits need no delta.
def numeric (b x y : Nat) := if x = b then 2 else if y = b then 1 else if x = y then 1 else 0
def label (b x : Nat) := if x = b then 0 else 1
def third (b x y : Nat) := if y = b then 0 else if x = b then 1 else if x = y then 1 else 2
def merged (b x y : Nat) := if numeric b x y = 2 then y else x

theorem merge_labels (b x y) : numeric b x y = numeric 0 (label b x) (third b x y) := by
  unfold numeric label third
  grind

theorem overlapping {b x y} (xb : x ≠ b) (yb : y ≠ b) (xy : x ≠ y) : numeric b x y = 0 := by
  simp [numeric,xb,yb,xy]

theorem independent {b x} (y) (xb : x ≠ b) :
    numeric b x b = 1 ∧ numeric b b y = 2 := by simp [numeric,xb]

theorem disjoint (b x y) : merged b x b = x ∧ merged b b y = y := by
  unfold merged numeric
  grind

def code : Choice → Nat
  | .ours => 1
  | .theirs => 2
  | .conflict => 0

def choose {α} [BEq α] (b x y : α) : Nat :=
  if x == y then 1 else numeric 0 (if x == b then 0 else 1) (if y == b then 0 else 2)

theorem executable {α} [BEq α] [LawfulBEq α] (b x y : α) :
    choose b x y = code (resolve (x == b) (y == b) (x == y)) := by
  unfold choose
  cases left : (x == b) <;> cases right : (y == b) <;> cases same : (x == y) <;> try rfl
  have eq := (eq_of_beq left).trans (eq_of_beq right).symm
  simp [eq] at same

theorem side (b x y : Nat) :
    choose b x y = if x = y then 1 else numeric b x y := by
  unfold choose numeric
  simp only [beq_iff_eq]
  grind

-- Even the all-equal case selects the same value.
theorem value (b x y : Nat) : (if choose b x y = 2 then y else x) = merged b x y := by
  rw [side,merged]
  split <;> grind

variable {α : Type} [BEq α] [LawfulBEq α]

theorem identical (b x : α) : choose b x x = 1 := by simp [choose]

theorem keep (b x : α) : choose b x b = 1 := by
  rw [executable]
  simp [resolve,code]

theorem take {b y : α} (diff : b ≠ y) : choose b b y = 2 := by
  simp [choose,numeric,diff]

theorem conflict {b x y : α} (xb : x ≠ b) (yb : y ≠ b) (xy : x ≠ y) :
    choose b x y = 0 := by simp [choose,numeric,xb,yb,xy]

def ConflictAt (b x y : Entries) :=
  ∃ q, choose (b.lookup q) (x.lookup q) (y.lookup q) = 0

-- The change itself is optional, as is the selected file. A present
-- deletion and an omitted edit must remain distinguishable.
def selected (b x y : Option String) : Option (Option (Option String)) :=
  match choose b x y with
  | 0 => none
  | 2 => some (some y)
  | _ => some none

def Resolved (b x y : Entries) (out : Changes) :=
  ∀ q, some (out.lookup q) = selected (b.lookup q) (x.lookup q) (y.lookup q)

theorem conflict_iff (b x y : Option String) : choose b x y = 0 ↔
    x ≠ b ∧ y ≠ b ∧ x ≠ y := by
  rw [executable,← divergent,merge]
  cases resolve (x == b) (y == b) (x == y) <;> simp [code]

theorem plan_conflict (b x y) : plan b x y = .error "conflict" ↔ ConflictAt b x y := by
  simp only [Tig.plan_conflict,ConflictAt,conflict_iff]

theorem conflicting_files {b x y} (bad : ConflictAt b x y) :
    ∃ k, x.lookup k ≠ b.lookup k ∧ y.lookup k ≠ b.lookup k ∧ x.lookup k ≠ y.lookup k := by
  obtain ⟨q,h⟩ := bad
  exact ⟨q,(conflict_iff _ _ _).mp h⟩

theorem impossible {b x y out} (done : Resolved b x y out) (bad : ConflictAt b x y) : False := by
  obtain ⟨q,h⟩ := bad
  have someValue := done q
  rw [selected,h] at someValue
  contradiction

theorem change (b x y : Option String) :
    selected b x y = (merge b x y).map (fun v => if v == x then none else some v) := by
  rw [selected,executable,merge]
  cases eq : resolve (x == b) (y == b) (x == y) with
  | conflict => rfl
  | ours => simp [code]
  | theirs =>
    have ne : y ≠ x := by rintro rfl; simp [resolve] at eq
    simp [code,ne]

theorem resolved {b x y out} (ok : plan b x y = .ok out) : Resolved b x y out := by
  intro q
  rw [change]
  have point := plan_effect ok q
  unfold decision at point
  rw [point]
  change some (out.lookup q) = Option.map _ (some (PathEffects.effect q (x.lookup q) out))
  rw [PathEffects.selected (plan_keys ok)]
  cases h : out.lookup q with
  | none => simp
  | some v =>
    have mem := lookup_member h
    simp only [plan] at ok
    split at ok
    · cases ok
      obtain ⟨k,_,got⟩ := List.mem_filterMap.mp mem
      unfold delta at got
      cases eq : decision b x y k <;> simp [eq] at got
      simp
      grind
    · contradiction

end Tig.Choices
