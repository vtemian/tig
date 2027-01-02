import Numbered

namespace Tig.Numbered.Log

-- Keep the cursor and the three observations independent as in
-- specs/Lib.antt. Replay supplies them from earlier rows only.
abbrev Cursor := Nat × Nat
abbrev Observations := Nat × Nat × Nat

def observe (e : Entry) (rs : List Entry) : Observations :=
  (latest e.name rs,published e.next rs,published e.second rs)

def parents (e : Entry) (o : Observations) :=
  if e.seq == 1 then
    e.name == 1 && e.expected == 0 && e.first == 0 && e.second == 0 && e.width == 0
  else if e.expected == 0 then o.2.1 == e.next
  else e.first == e.expected && e.second == o.2.2

def eligible (e : Entry) (o : Observations) :=
  e.name != 0 && e.next != 0 && e.expected != e.next && e.kind == 3 && parents e o

def evaluate (p : Cursor) (e : Entry) (o : Observations) (g : Nat) : Nat :=
  if o.1 != e.expected then 2
  else if g != 0 && g != e.next then 3
  else if successor p e && eligible e o then 1 else 0

theorem decision_eq (rs e g) :
    decision rs e g = evaluate (cursor rs) e (observe e rs) g := by
  simp only [decision,precondition,evaluate,observe,eligible,parents,parentage,Bool.and_assoc]
  split <;> simp
  split <;> simp

theorem stale {p e o g} (diff : o.1 ≠ Entry.expected e) : evaluate p e o g = 2 := by
  simp [evaluate,diff]

theorem accepted {p e o g} (ok : evaluate p e o g = 1) :
    o.1 = e.expected ∧ successor p e = true ∧ eligible e o = true ∧
    evaluate p e o 0 = 1 ∧ (g ≠ 0 → e.next = g) := by
  unfold evaluate at ok
  split at ok
  · contradiction
  · next current =>
    split at ok
    · contradiction
    · next pin =>
      split at ok
      · next good =>
        simp only [Bool.and_eq_true,bne_iff_ne] at current pin good
        have current : o.1 = e.expected := Classical.byContradiction current
        exact ⟨current,good.1,good.2,by simp [evaluate,current,good.1,good.2],
          fun nz => (Classical.byContradiction fun ne => pin ⟨nz,ne⟩).symm⟩
      · contradiction

theorem pinned {p e o g} (ok : evaluate p e o g = 1) (nz : g ≠ 0) : e.next = g :=
  (accepted ok).2.2.2.2 nz

theorem sealed {p e} (ok : successor p e = true) :
    e.seq = p.1 + 1 ∧ e.previous = p.2 ∧ e.stamp ≠ 0 ∧ e.stamp = e.calculated := by
  simpa [successor,and_assoc] using ok

theorem snapshot {e o} (ok : eligible e o = true) :
    e.name ≠ 0 ∧ e.next ≠ 0 ∧ e.expected ≠ e.next ∧ e.kind = 3 ∧ parents e o = true := by
  simpa [eligible,and_assoc] using ok

theorem genesis {e o} (ok : eligible e o = true) (first : e.seq = 1) :
    e.name = 1 ∧ e.expected = 0 ∧ e.first = 0 ∧ e.second = 0 ∧ e.width = 0 := by
  simpa [parents,first,and_assoc] using (snapshot ok).2.2.2.2

theorem branch {e o} (ok : eligible e o = true) (later : e.seq ≠ 1)
    (absent : e.expected = 0) : o.2.1 = e.next := by
  simpa [parents,later,absent] using (snapshot ok).2.2.2.2

theorem update {e o} (ok : eligible e o = true) (existsRef : e.expected ≠ 0) :
    e.first = e.expected ∧ e.second = o.2.2 := by
  have later : e.seq ≠ 1 := fun first => existsRef (genesis ok first).2.1
  simpa [parents,later,existsRef] using (snapshot ok).2.2.2.2

abbrev Target := Nat × Nat × Nat × Nat
abbrev Change := Nat × Nat
def target (e : Entry) : Target := (e.kind,e.first,e.second,e.width)
def Bound (table : Nat → Target) (rs : List Entry) := ∀ e ∈ rs, table e.next = target e
def Legal (table : Nat → Target) (x : Change) :=
  x.2 ≠ 0 ∧ (table x.2).1 = 3 ∧ x.1 ≠ x.2 ∧ (x.1 ≠ 0 → (table x.2).2.1 = x.1)

def project (name : Nat) : List Entry → List Change
  | [] => []
  | r::rs => if name == r.name then (r.expected,r.next)::project name rs else project name rs

def tip : List Change → Nat
  | [] => 0
  | e::_ => e.2

def Valid (table : Nat → Target) : List Change → Prop
  | [] => True
  | x::xs => tip xs = x.1 ∧ Legal table x ∧ Valid table xs

theorem projected (name rs) : tip (project name rs) = latest name rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [project,latest]; split <;> first | rfl | exact ih

theorem legal {table : Nat → Target} {e o} (bound : table e.next = target e)
    (ok : eligible e o = true) : Legal table (e.expected,e.next) := by
  obtain ⟨_,nz,ne,snap,_⟩ := snapshot ok
  exact ⟨nz,by simpa [bound,target] using snap,ne,fun h => by simpa [bound,target] using (update ok h).1⟩

theorem split_row {e rs} (ok : audit (e::rs) = true) :
    evaluate (cursor rs) e (observe e rs) 0 = 1 ∧ audit rs = true := by
  simpa [audit,decision_eq] using ok

theorem valid {table rs} (name) (bound : Bound table rs) (ok : audit rs = true) :
    Valid table (project name rs) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨step,earlier⟩ := split_row ok
    have tail := ih (fun e h => bound e (.tail _ h)) earlier
    rw [project]
    split
    · next hit =>
      have facts := accepted step
      rw [beq_iff_eq.mp hit]
      exact ⟨(projected _ _).trans facts.1,legal (bound r (.head _)) facts.2.2.1,
        (beq_iff_eq.mp hit) ▸ tail⟩
    · exact tail

theorem found {i rs} :
    published i rs ≠ 0 ↔ i ≠ 0 ∧ ∃ e ∈ rs, e.next = i := by
  induction rs with
  | nil => simp [published]
  | cons e rs ih =>
    by_cases hit : i = e.next
    · simp [published,hit]
    · simp [published,hit,Ne.symm hit,ih]

theorem origin {e rs} (ok : audit (e::rs) = true) (later : e.seq ≠ 1)
    (absent : e.expected = 0) : ∃ r ∈ rs, r.next = e.next := by
  have allowed := (accepted (split_row ok).1).2.2.1
  have same : published e.next rs = e.next := branch allowed later absent
  exact (found.mp (by rw [same]; exact (snapshot allowed).2.1 : published e.next rs ≠ 0)).2

theorem second {e rs} (ok : audit (e::rs) = true) (existsRef : e.expected ≠ 0)
    (merge : e.second ≠ 0) : ∃ r ∈ rs, r.next = e.second := by
  have same : e.second = published e.second rs :=
    (update (accepted (split_row ok).1).2.2.1 existsRef).2
  exact (found.mp (by rw [← same]; exact merge : published e.second rs ≠ 0)).2

def covered (rs : List Entry) (ids : List Nat) := ids.all fun i => published i rs != 0

def recover (tail : Cursor) (rs : List Entry) (ids : List Nat) :=
  let p := cursor rs
  p.1 != 0 && p.1 == tail.1 && p.2 == tail.2 && audit rs && covered rs ids

theorem checked {tail rs ids} : recover tail rs ids = true ↔
    audit rs = true ∧ covered rs ids = true ∧ cursor rs = tail ∧ tail.1 ≠ 0 := by
  simp only [recover,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Prod.ext_iff]
  grind

theorem complete {rs ids} (ok : covered rs ids = true) :
    ∀ i ∈ ids, ∃ e ∈ rs, e.next = i :=
  fun i mem => (found.mp (bne_iff_ne.mp (List.all_eq_true.mp ok i mem))).2

theorem sequence {rs} (ok : audit rs = true) : (cursor rs).1 = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨step,past⟩ := split_row ok
    exact (sealed (accepted step).2.1).1.trans (congrArg Nat.succ (ih past))

theorem append {rs e g} (ok : audit rs = true) (step : decision rs e g = 1) :
    audit (e::rs) = true ∧ latest e.name (e::rs) = e.next ∧
    ∀ name, name ≠ e.name → latest name (e::rs) = latest name rs := by
  rw [decision_eq] at step
  exact ⟨by simp [audit,decision_eq,(accepted step).2.2.2.1,ok],by simp [latest],
    fun name diff => by simp [latest,diff]⟩

-- Same count, valid genesis and fully covered ID, but the wrong seal.
private def firstRow : Entry := ⟨1,0,2,3,0,0,0,1,0,8,8⟩
#guard recover (1,8) [firstRow] [2]
#guard !(recover (1,9) [firstRow] [2])
#guard !(recover (1,8) [firstRow] [2,3])

end Tig.Numbered.Log
