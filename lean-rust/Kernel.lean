import Std

namespace Tig

inductive Choice where
  | conflict | ours | theirs
  deriving DecidableEq, Repr

-- A value can be absent, including when a side deletes a path.
def resolve (oursBase theirsBase agree : Bool) : Choice :=
  if agree || theirsBase then .ours else if oursBase then .theirs else .conflict

def merge (base ours theirs : Option String) : Option (Option String) :=
  match resolve (ours == base) (theirs == base) (ours == theirs) with
  | .ours => some ours
  | .theirs => some theirs
  | .conflict => none

theorem independent (b x : Option String) :
    merge b b x = some x ∧ merge b x b = some x := by
  by_cases h : b = x
  · subst x; simp [merge, resolve]
  · simp [merge, resolve, h, Ne.symm h]

theorem divergent (b x y : Option String) :
    merge b x y = none ↔ x ≠ b ∧ y ≠ b ∧ x ≠ y := by
  simp [merge, resolve]
  split <;> simp_all <;> grind

inductive Install where
  | insert | reuse | reject
  deriving DecidableEq, Repr

def reserve (occupied equal : Bool) : Install :=
  if !occupied then .insert else if equal then .reuse else .reject

theorem immutable (equal : Bool) :
    reserve true equal ≠ .insert ∧ (reserve true equal = .reuse ↔ equal = true) := by
  cases equal <;> decide

inductive Verdict where
  | accept | conflict | invalid
  deriving DecidableEq, Repr

-- The decoder already checked the seal, ref, nonempty ID and snapshot type.
def eligible (initial creation genesis published first second changed : Bool) : Bool :=
  changed && (if initial then creation && genesis
              else if creation then published else first && second)

def decideWrite (cas guard valid : Bool) : Verdict :=
  if !cas || !guard then .conflict else if valid then .accept else .invalid

theorem authorized (c g v : Bool) :
    decideWrite c g v = .accept ↔ c = true ∧ g = true ∧ v = true := by
  cases c <;> cases g <;> cases v <;> decide

theorem conflict (c g v : Bool) :
    decideWrite c g v = .conflict ↔ c = false ∨ g = false := by
  cases c <;> cases g <;> cases v <;> decide

theorem update (gen seen p q d : Bool) :
    eligible false false gen seen p q d = true ↔ d = true ∧ p = true ∧ q = true := by
  simp [eligible]

theorem branch (gen seen p q d : Bool) :
    eligible false true gen seen p q d = true ↔ d = true ∧ seen = true := by
  simp [eligible]

end Tig

open Tig

-- Render exhaustive matches, so Rust type-checks every outcome and its arity.
private def table (name ty : String) (args : List String) (f : List Bool → String) : IO Unit := do
  let join := String.intercalate ", "
  let params := join (args.map (· ++ ": bool"))
  IO.println (s!"pub fn {name}({params}) -> {ty}" ++ " {")
  IO.println (s!"    match ({join args})" ++ " {")
  for i in [:2 ^ args.length] do
    let bits := (List.range args.length).map (i.testBit ·)
    IO.println s!"        ({join (bits.map toString)}) => {f bits},"
  IO.println "    }\n}"

def main : IO Unit := do
  table "resolve" "Choice" ["ours_base", "theirs_base", "agree"] fun b =>
    match resolve b[0]! b[1]! b[2]! with
    | .ours => "Choice::Ours" | .theirs => "Choice::Theirs" | .conflict => "Choice::Conflict"
  table "reserve" "Install" ["occupied", "equal"] fun b =>
    match reserve b[0]! b[1]! with
    | .insert => "Install::Insert" | .reuse => "Install::Reuse" | .reject => "Install::Reject"
  table "eligible" "bool" ["initial", "creation", "genesis", "published", "first", "second", "changed"]
    fun b => toString (eligible b[0]! b[1]! b[2]! b[3]! b[4]! b[5]! b[6]!)
  table "decide" "Verdict" ["cas", "guard", "valid"] fun b =>
    match decideWrite b[0]! b[1]! b[2]! with
    | .accept => "Verdict::Accept" | .conflict => "Verdict::Conflict" | .invalid => "Verdict::Invalid"
