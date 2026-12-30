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

-- Authenticated events, newest first. The snapshot decoder supplies
-- first/second and emptyTree from the immutable object named by next.
structure Event where
  name : String
  expected : Option String
  next : String
  first : Option String
  second : Option String
  emptyTree : Bool
  deriving DecidableEq, Repr

abbrev Journal := List Event

def head (name : String) : Journal → Option String
  | [] => none
  | e :: past => if e.name == name then some e.next else head name past

def seen (j : Journal) (id : String) := j.any (·.next == id)

def valid (j : Journal) (e : Event) :=
  eligible j.isEmpty e.expected.isNone
    (e.name == "main" && e.first.isNone && e.second.isNone && e.emptyTree)
    (seen j e.next) (e.first == e.expected)
    (e.second.all (seen j)) (e.expected != some e.next)

def check (j : Journal) (e : Event) (required : Option String) :=
  decideWrite (head e.name j == e.expected) (required.all (· == e.next)) (valid j e)

def replay : Journal → Bool
  | [] => true -- builder state before genesis, never a valid footer
  | e :: past => replay past && check past e none == .accept

def recover (j : Journal) (name : String) : Option (Option String) :=
  if !j.isEmpty && replay j then some (head name j) else none

theorem stale {j} {e : Event} {g} (h : head e.name j ≠ e.expected) :
    check j e g = .conflict := by
  simp [check, conflict, h]

theorem requiredID {j e id} (h : check j e (some id) = .accept) :
    id = e.next := by
  simpa [Option.all] using ((authorized ..).mp h).2.1

theorem accepted {j e g} (h : check j e g = .accept) (ok : replay j = true) :
    replay (e :: j) = true := by
  obtain ⟨cas, _, shape⟩ := (authorized ..).mp h
  simp [replay, ok, check, authorized, cas, shape, Option.all]

theorem parent {j e g old} (h : check j e g = .accept)
    (tip : head e.name j = some old) : e.first = some old := by
  obtain ⟨cas, _, shape⟩ := (authorized ..).mp h
  have exp : e.expected = some old := (eq_of_beq cas).symm.trans tip
  cases j with
  | nil => simp [head] at tip
  | cons last past =>
    simp [valid, exp, eligible] at shape
    grind

-- Only the post-sync case can issue a receipt. A failure before rename
-- leaves the old journal, between rename and sync either version can survive.
inductive Phase where
  | beforeRename | renamed | synced
  deriving DecidableEq

def restart (j : Journal) (e : Event) (g : Option String) (p : Phase)
    (newSurvives : Bool) : Journal :=
  if check j e g == .accept &&
      (p == .synced || (p == .renamed && newSurvives)) then e :: j else j

theorem receipt {j e g} (h : check j e g = .accept) (disk : Bool) :
    restart j e g .synced disk = e :: j := by simp [restart, h]

-- An arbitrary finite sequence of attempts, including rejected operations.
inductive Runs : Journal → Journal → Prop where
  | stop (j) : Runs j j
  | step {j k} (prev : Runs j k) (e g p disk) : Runs j (restart k e g p disk)

inductive Chain (j : Journal) (root : String) : String → Prop where
  | here : Chain j root root
  | extend {id e} : Chain j root id → e ∈ j → e.first = some id → Chain j root e.next

theorem liftChain {j root id} (c : Chain j root id) (e : Event) :
    Chain (e :: j) root id := by
  induction c with
  | here => exact .here
  | extend _ mem first ih => exact .extend ih (List.mem_cons_of_mem _ mem) first

theorem retention {j k : Journal} {ack : Event}
    (runs : Runs (ack :: j) k)
    (start : replay (ack :: j) = true) :
    ack ∈ k ∧ replay k = true ∧
      ∃ tip, head ack.name k = some tip ∧ Chain k ack.next tip := by
  induction runs with
  | stop =>
    exact ⟨by simp, start, ack.next, by simp [head], .here⟩
  | @step l prev e g p disk ih =>
    unfold restart
    split
    · next h =>
      have win := eq_of_beq (Bool.and_eq_true_iff.mp h).1
      obtain ⟨mem, validLog, tip, current, chain⟩ := ih
      refine ⟨List.mem_cons_of_mem _ mem, accepted win validLog, ?_⟩
      by_cases same : e.name = ack.name
      · exact ⟨e.next, by simp [head, same],
          .extend (liftChain chain e) (by simp) (parent win (same.symm ▸ current))⟩
      · exact ⟨tip, by simp [head, same, current], liftChain chain e⟩
    · exact ih

theorem recoveredReceipt {j ack g disk k} (ok : replay j = true)
    (h : check j ack g = .accept) (runs : Runs (restart j ack g .synced disk) k) :
    ack ∈ k ∧ ∃ tip, recover k ack.name = some (some tip) ∧ Chain k ack.next tip := by
  rw [receipt h] at runs
  obtain ⟨mem, validLog, tip, latest, chain⟩ := retention runs (accepted h ok)
  have nonempty : k ≠ [] := by intro eq; simp [eq] at mem
  exact ⟨mem, tip, by simp [recover, nonempty, validLog, latest], chain⟩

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
