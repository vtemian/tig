import References
import Unicode

namespace Tig.Numbered

-- Numeric model of specs/Lib.antt, successor through audit. Zero is
-- reserved for absence. Token allocation itself is outside this model.
structure Index where
  id : String → Nat
  unique : Function.Injective id
  positive : ∀ s, id s ≠ 0
  main : id "main" = 1

structure Entry where
  name : Nat
  expected : Nat
  next : Nat
  kind : Nat
  first : Nat
  second : Nat
  width : Nat
  seq : Nat
  previous : Nat
  stamp : Nat
  calculated : Nat

def cursor : List Entry → Nat × Nat
  | [] => (0,0)
  | r::_ => (r.seq,r.stamp)

def latest (name : Nat) : List Entry → Nat
  | [] => 0
  | r::rs => if name == r.name then r.next else latest name rs

def published (id : Nat) : List Entry → Nat
  | [] => 0
  | r::rs => if id == r.next then id else published id rs

def successor (p : Nat × Nat) (r : Entry) :=
  r.seq == p.1 + 1 && r.previous == p.2 && r.stamp != 0 && r.stamp == r.calculated

def parentage (past : List Entry) (r : Entry) :=
  if r.seq == 1 then
    r.name == 1 && r.expected == 0 && r.first == 0 && r.second == 0 && r.width == 0
  else if r.expected == 0 then published r.next past == r.next
  else r.first == r.expected && r.second == published r.second past

def precondition (past : List Entry) (r : Entry) (required : Nat) : Nat :=
  if latest r.name past != r.expected then 2
  else if required != 0 && required != r.next then 3
  else 1

def decision (past : List Entry) (r : Entry) (required : Nat) : Nat :=
  let status := precondition past r required
  if status != 1 then status
  else if successor (cursor past) r && r.name != 0 && r.next != 0 &&
      r.expected != r.next && r.kind == 3 && parentage past r then 1
  else 0

def audit : List Entry → Bool
  | [] => true
  | r::rs => decision rs r 0 == 1 && audit rs

variable (a : Index)

def token : Option String → Nat
  | none => 0
  | some s => a.id s

@[simp] private theorem same (s t : String) : a.id s = a.id t ↔ s = t :=
  ⟨fun h => a.unique h,congrArg a.id⟩

@[simp] private theorem eq_token (x y : Option String) :
    token a x = token a y ↔ x = y := by
  cases x <;> cases y <;> simp [token,a.positive,Ne.symm (a.positive _)]

@[simp] private theorem main_id (s : String) : a.id s = 1 ↔ s = "main" :=
  ⟨fun h => a.unique (h.trans a.main.symm),fun h => h ▸ a.main⟩

-- Use the decoded snapshot's actual width, the computed stamp and
-- the cursor of the preceding, already framed history.
def number (past : List Entry) (e : Event) (width : Nat) (stamp : String) : Entry :=
  let p := cursor past
  ⟨a.id e.name,token a e.expected,a.id e.next,3,token a e.first,token a e.second,
   width,p.1+1,p.2,a.id stamp,a.id stamp⟩

-- Input rows are newest first. lastSeal consumes the opposite order.
def entries : List BoundRow → List Entry
  | [] => []
  | b::bs =>
    let stamp := b.1.seal (lastSeal "" (bs.reverse.map Prod.fst))
    number a (entries bs) (bindEvent b) b.2.tree.length stamp :: entries bs

def history (bs : List BoundRow) := bs.map bindEvent

theorem latest_exact (bs : List BoundRow) (s : String) :
    latest (a.id s) (entries a bs) = token a (head s (history bs)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [entries,latest,ih,show history (b::bs) = bindEvent b :: history bs from rfl,head]
    by_cases h : s = (bindEvent b).name
    · simp [number,h,token]
    · simp [number,h,Ne.symm h]

theorem published_exact (bs : List BoundRow) (s : String) :
    published (a.id s) (entries a bs) = if seen (history bs) s then a.id s else 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [entries,published,ih]
    by_cases h : s = (bindEvent b).next
    · simp [number,h,history,seen]
    · rw [show seen (history (b::bs)) s = ((bindEvent b).next == s || seen (history bs) s) from rfl,
        beq_eq_false_iff_ne.mpr (Ne.symm h)]
      simp [number,h]

private theorem earlier (bs : List BoundRow) (x : Option String) :
    (token a x == published (token a x) (entries a bs)) = x.all (seen (history bs)) := by
  cases x with
  | none =>
    have zero (rs : List Entry) : published 0 rs = 0 := by
      induction rs <;> simp_all [published]
    simp [token,zero,Option.all]
  | some s =>
    simp [token,published_exact,Option.all]
    split <;> simp_all [a.positive]

private theorem seq_one (bs : List BoundRow) :
    ((cursor (entries a bs)).1 + 1 == 1) = (history bs).isEmpty := by
  cases bs <;> simp [entries,cursor,history,number]

theorem parentage_exact (bs : List BoundRow) (b : BoundRow) (stamp : String) :
    let j := history bs
    let e := bindEvent b
    parentage (entries a bs) (number a (entries a bs) e b.2.tree.length stamp) =
      (if j.isEmpty then e.expected.isNone &&
         (e.name == "main" && e.first.isNone && e.second.isNone && e.emptyTree)
       else if e.expected.isNone then seen j e.next
       else (e.first == e.expected) && e.second.all (seen j)) := by
  have zero (x : Option String) : (token a x == 0) = x.isNone := by
    cases x <;> simp [token,a.positive]
  have width : (b.2.tree.length == 0) = (bindEvent b).emptyTree := by
    cases b with | mk row snap => cases snap with | mk _ _ tree => cases tree <;> rfl
  have appeared (s) : (published (a.id s) (entries a bs) == a.id s) = seen (history bs) s := by
    rw [published_exact]
    cases seen (history bs) s <;> simp [Ne.symm (a.positive s)]
  simp only [parentage,number,seq_one,zero,width,earlier,appeared]
  apply Bool.eq_iff_iff.mpr
  split <;> simp <;> grind

-- Preserve the separate stale and guarded-result tags. The executable
-- check maps both to Verdict.conflict, reported at the CLI as status 3.
def status (j : Journal) (e : Event) (g : Option String) : Nat :=
  if head e.name j != e.expected then 2
  else if g.all (· == e.next) then (if valid j e then 1 else 0)
  else 3

theorem decision_exact (bs : List BoundRow) (b : BoundRow) (stamp : String) (g : Option String) :
    decision (entries a bs)
      (number a (entries a bs) (bindEvent b) b.2.tree.length stamp) (token a g) =
    status (history bs) (bindEvent b) g := by
  have shape := parentage_exact a bs b stamp
  have guardEq (s) :
      (token a g != 0 && token a g != a.id s) = !(g.all (· == s)) := by
    cases g <;> apply Bool.eq_iff_iff.mpr <;> simp [token,a.positive,Option.all,bne_iff_ne]
  have equal (x y) : (token a x != token a y) = (x != y) := by
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne]
  have changed (x y) : (token a x != a.id y) = (x != some y) := equal x (some y)
  dsimp only at shape
  rw [decision,shape]
  simp only [precondition,number,latest_exact,guardEq,successor]
  simp only [changed,equal,status,valid,eligible]
  generalize bindEvent b = e
  generalize history bs = j
  by_cases cas : head e.name j = e.expected <;>
    cases g.all (· == e.next) <;> simp [cas,a.positive]

def asVerdict : Nat → Verdict
  | 0 => .invalid
  | 1 => .accept
  | _ => .conflict

theorem verdict (j : Journal) (e : Event) (g : Option String) :
    check j e g = asVerdict (status j e g) := by
  unfold check decideWrite status
  by_cases cas : head e.name j = e.expected <;> cases g.all (· == e.next) <;>
    cases valid j e <;> simp [cas,asVerdict]

theorem audit_exact (bs : List BoundRow) : audit (entries a bs) = replay (history bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [entries,audit,ih,← show token a none = 0 from rfl,decision_exact]
    change _ = replay (bindEvent b :: history bs)
    rw [replay,verdict]
    generalize status (history bs) (bindEvent b) none = n
    cases n with
    | zero => simp [asVerdict]
    | succ n => cases n <;> simp [asVerdict]

theorem renamed (other : Index) (v : View) (s : String) :
    audit (entries a v.rows.reverse) = audit (entries other v.rows.reverse) ∧
    latest (a.id s) (entries a v.rows.reverse) = token a (v.refs.lookup s) ∧
    latest (other.id s) (entries other v.rows.reverse) = token other (v.refs.lookup s) := by
  rw [audit_exact,audit_exact,latest_exact,latest_exact,refs_latest]
  exact ⟨rfl,rfl,rfl⟩

-- An actual proposal already carries its successful CLI decision.
theorem proposal (p : Proposal) :
    let rs := entries a p.prior.rows.reverse
    let stamp := p.row.seal (lastSeal "" (p.prior.rows.map Prod.fst))
    audit rs = true ∧
      decision rs (number a rs p.event p.target.tree.length stamp) (token a p.guardID) = 1 := by
  dsimp only
  constructor
  · rw [audit_exact]
    exact p.prior.checked
  · have eq := decision_exact a p.prior.rows.reverse (p.row,p.target)
      (p.row.seal (lastSeal "" (p.prior.rows.map Prod.fst))) p.guardID
    refine eq.trans ?_
    have h := p.allowed
    change check p.prior.log p.event p.guardID = .accept at h
    rw [verdict] at h
    change status p.prior.log p.event p.guardID = _
    generalize status p.prior.log p.event p.guardID = n at *
    cases n with
    | zero => contradiction
    | succ n => cases n <;> first | rfl | contradiction

-- A concrete family witnesses the unbounded natural-number assumption.
-- It is only for the proof, and does not allocate runtime tokens.
private def encode : Bytes → Nat
  | [] => 0
  | b::bs => 256 * encode bs + b.toNat + 1

private theorem unique_bytes : Function.Injective encode := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [encode]
  | cons b bs ih =>
    intro ys
    cases ys with
    | nil => simp [encode]
    | cons c cs =>
      simp only [encode,List.cons.injEq]
      intro h
      have hb := b.toNat_lt
      have hc := c.toNat_lt
      exact ⟨UInt8.toNat_inj.mp (by omega),ih (by omega)⟩

def exampleIndex (offset : Nat) : Index where
  id s := if s = "main" then 1 else encode (utf8 s) + offset + 2
  unique := by
    intro x y
    dsimp
    split <;> split <;> intro eq
    · grind
    · omega
    · omega
    · exact utf8_injective (unique_bytes (by omega))
  positive := by intro s; split <;> omega
  main := by simp

end Tig.Numbered
