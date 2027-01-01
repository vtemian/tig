import Families

namespace Tig.Continuity

-- An edge on disk needs the exact file and decoder result. A wire
-- descendant needs only bytes with the right address and first parent.
inductive Path (f : Probe.Files) (root : String) : String → Prop where
  | origin : TreeBacked f root → Path f root root
  | child {old key s} : Path f root old → Authenticated f key s → s.first = old → Path f root key

inductive Descendant (root : String) : String → Prop where
  | origin : Descendant root root
  | child {old raw s} : Descendant root old → readSnapshot raw = .ok s → s.first = old →
      Descendant root (address raw)

theorem file_iff {f key s} :
    Authenticated f key s ↔
      ∃ raw, f key = some raw ∧ address raw = key ∧ readSnapshot raw = .ok s := by
  constructor
  · intro h; exact ⟨_,h⟩
  · rintro ⟨raw,file,hash,ok⟩
    cases (snapshot_inverse ok).1
    exact ⟨file,hash,ok⟩

theorem Path.descendant {f root tip} (path : Path f root tip) : Descendant root tip := by
  induction path with
  | origin => exact .origin
  | child _ file first ih =>
    rw [← file.2.1]
    exact .child ih file.2.2 first

theorem Path.grow {f g root tip} (path : Path f root tip) (keep : Extends f g) : Path g root tip := by
  induction path with
  | origin root => exact .origin (keep.tree root)
  | child _ file first ih => exact .child ih (keep.auth file) first

theorem Path.trans {f root mid tip} (a : Path f root mid) (b : Path f mid tip) :
    Path f root tip := by
  induction b with
  | origin => exact a
  | child _ file first ih => exact .child ih file first

theorem Path.present {f root tip} (path : Path f root tip) : tip ≠ "" := by
  have auth : ∃ s, Authenticated f tip s := by
    cases path with
    | origin tree => obtain ⟨s,file,_⟩ := tree; exact ⟨s,file⟩
    | child _ file _ => exact ⟨_,file⟩
  obtain ⟨s,file⟩ := auth
  have size := address_length (snapshot s)
  rw [file.2.1] at size
  intro empty
  rw [empty] at size
  contradiction

theorem row {f} {v : View} {e} (ground : Grounded f v.rows) (mem : e ∈ v.log) :
    ∃ s, Authenticated f e.next s ∧ e.first = (if s.first.isEmpty then none else some s.first) := by
  simp only [View.log,events,List.mem_map,List.mem_reverse] at mem
  obtain ⟨pair,h,rfl⟩ := mem
  exact ⟨pair.2,ground pair h,rfl⟩

theorem along {f} {v : View} {root tip} (ground : Grounded f v.rows) (start : TreeBacked f root)
    (chain : Chain v.log root tip) : Path f root tip := by
  induction chain with
  | here => exact .origin start
  | extend _ edge first ih =>
    obtain ⟨s,file,eq⟩ := row ground edge
    rw [eq] at first
    split at first
    · contradiction
    exact .child ih file (Option.some.inj first)

theorem Path.chain {f} {v : View} {root tip} (path : Path f root tip)
    (ground : Grounded f v.rows) (listed : seen v.log tip = true) : Chain v.log root tip := by
  induction path with
  | origin => exact .here
  | @child old key s prior file first ih =>
    obtain ⟨e,mem,hit⟩ := List.any_eq_true.mp listed
    have same := eq_of_beq hit
    subst key
    obtain ⟨t,auth,eq⟩ := row ground mem
    cases file.same auth
    have firstParent : e.first = some old := by
      rw [eq,first,if_neg (fun h => prior.present (empty_expected h))]
    exact .extend (ih (earlier v.checked (grounded_immutable ground) mem firstParent).1)
      mem firstParent

def Cycle (f : Probe.Files) (id : String) :=
  ∃ s, Authenticated f id s ∧ Path f id s.first

private theorem rotate {f id key s} (file : Authenticated f id s) (first : s.first = key)
    (back : Path f id key) (root : TreeBacked f key) : Cycle f key := by
  cases back with
  | origin => exact ⟨s,file,by rw [first]; exact .origin root⟩
  | @child old key t prior last link =>
    have step : Path f key id := .child (.origin root) file first
    exact ⟨t,last,by rw [link]; exact step.trans prior⟩

theorem Family.listed {f j id} (h : Family f j id) : seen j id = true := by
  cases h with | node listed => exact listed

-- Rotate a putative cycle onto the strictly smaller first-parent
-- derivation. No ordering of the journal or collision axiom is used.
theorem Family.acyclic {f j id} (h : Family f j id) (closed : ClosedLog f j) : ¬ Cycle f id := by
  induction h with
  | @node id s _ file left _ ih _ =>
    rintro ⟨t,auth,path⟩
    cases file.same auth
    have prior := left path.present
    exact ih path.present (rotate file rfl path (closed.published prior.listed))

theorem no_return {f j next tip s} (fam : Family f j next) (closed : ClosedLog f j)
    (auth : Authenticated f next s) (path : Path f next tip) : tip ≠ s.first := by
  rintro rfl
  exact fam.acyclic closed ⟨s,auth,path⟩

theorem passed {old lower disk j next tip s expected}
    (initial : Authenticated old next s) (step : expected ≠ "" → s.first = expected)
    (prior : Extends old lower) (closed : ClosedLog lower j) (kept : Path lower next tip)
    (present : seen j next = true) (grow : Extends lower disk) (all : Complete disk j) :
    tip ≠ expected := by
  rintro rfl
  exact no_return (all _ present) (closed.grow grow) ((prior.trans grow).auth initial)
    (kept.grow grow) (step kept.present).symm

end Tig.Continuity
