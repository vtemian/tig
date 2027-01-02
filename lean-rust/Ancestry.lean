import Std.Data.TreeSet
import Ledger

namespace Tig

def parents (e : Event) := e.first.toList ++ e.second.toList

inductive Ancestor (j : Journal) (tip : String) : String → Prop where
  | self : Ancestor j tip tip
  | step {e id} : e ∈ j → Ancestor j tip e.next → id ∈ parents e → Ancestor j tip id

def follow (ids : List String) (e : Event) :=
  if e.next ∈ ids then parents e ++ ids else ids

-- Newest to oldest, so the first publication of a child precedes its
-- parents in the scan. Duplicate branch tips are harmless.
def walk (j : Journal) (tip : String) := j.foldl follow [tip]

def closed (j : Journal) (xs : List String) :=
  j.all fun e => !xs.contains e.next || (parents e).all xs.contains

theorem walk_sound (j : Journal) (tip : String) :
    tip ∈ walk j tip ∧ ∀ x ∈ walk j tip, Ancestor j tip x := by
  have invariant (todo : Journal) (sub : todo ⊆ j) (ids : List String)
      (self : tip ∈ ids) (ok : ∀ x ∈ ids, Ancestor j tip x) :
      tip ∈ todo.foldl follow ids ∧ ∀ x ∈ todo.foldl follow ids, Ancestor j tip x := by
    induction todo generalizing ids with
    | nil => exact ⟨self,ok⟩
    | cons e tail ih =>
      rw [List.foldl_cons]
      apply ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      · unfold follow; split <;> simp [self]
      · intro x hx
        unfold follow at hx
        split at hx
        · next h =>
          rcases List.mem_append.mp hx with p | old
          · exact .step (sub (by simp : e ∈ e::tail)) (ok _ h) p
          · exact ok _ old
        · exact ok _ hx
  exact invariant j (by simp) _ (by simp) (by simp; exact .self)

theorem walk_exact {j tip} (h : closed j (walk j tip) = true) (x) :
    x ∈ walk j tip ↔ Ancestor j tip x := by
  refine ⟨(walk_sound j tip).2 x,?_⟩
  intro path
  induction path with
  | self => exact (walk_sound j tip).1
  | @step e id mem _ edge ih =>
    have step := List.all_eq_true.mp h e mem
    simp [ih] at step
    exact step id edge

def common (j : Journal) (a b : String) :=
  (Std.TreeSet.ofList ((walk j a).filter (walk j b).contains)).toList

def frontier (j : Journal) (a b : String) : List String :=
  let both := common j a b
  both.filter fun x => !j.any (fun e => both.contains e.next && (parents e).contains x)

def base (j : Journal) (a b : String) : Result String :=
  if seen j a && seen j b && closed j (walk j a) && closed j (walk j b) then
    match frontier j a b with
    | [id] => .ok id
    | _ => .error "conflict"
  else .error "conflict"

def Maximal (j : Journal) (a b x : String) :=
  Ancestor j a x ∧ Ancestor j b x ∧
  ∀ e ∈ j, Ancestor j a e.next → Ancestor j b e.next → x ∉ parents e

theorem maximal_exact {j a b} (left : closed j (walk j a) = true)
    (right : closed j (walk j b) = true) (x : String) :
    x ∈ frontier j a b ↔ Maximal j a b x := by
  have both (k : String) : k ∈ common j a b ↔ Ancestor j a k ∧ Ancestor j b k := by
    simp [common,walk_exact left,walk_exact right]
  simp [frontier,both,Maximal,and_assoc]

theorem sole_base {j a b id} (ok : base j a b = .ok id) (x : String) :
    Maximal j a b x ↔ x = id := by
  unfold base at ok
  split at ok
  · next valid =>
    simp only [Bool.and_eq_true] at valid
    rw [← maximal_exact valid.1.2 valid.2]
    split at ok
    · next eq => cases ok; simp [eq]
    · contradiction
  · contradiction

end Tig
