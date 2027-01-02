import Intern
import Observations

namespace Tig.Numbered.Renaming

-- Two processes need not assign the same token to a byte string.
def Same (a b : Dictionary) (i j : Nat) :=
  ∃ raw, a.lookup raw = some i ∧ b.lookup raw = some j

variable {a b : Dictionary} {i j x y : Nat} {r s : Entry} {rs ss : List Entry}

theorem Same.compare (p : Same a b i j) (q : Same a b x y) : (i == x) = (j == y) := by
  obtain ⟨u,iu,ju⟩ := p
  obtain ⟨v,xv,yv⟩ := q
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro eq
    cases Dictionary.unique_token (iu.trans (congrArg some eq)) xv
    exact Option.some.inj (ju.symm.trans yv)
  · intro eq
    cases Dictionary.unique_token (ju.trans (congrArg some eq)) yv
    exact Option.some.inj (iu.symm.trans xv)

theorem Same.different (p : Same a b i j) (q : Same a b x y) : (i != x) = (j != y) :=
  congrArg Bool.not (p.compare q)

structure Pair (a b : Dictionary) (r s : Entry) : Prop where
  name : Same a b r.name s.name
  expected : Same a b r.expected s.expected
  next : Same a b r.next s.next
  kind : r.kind = s.kind
  first : Same a b r.first s.first
  second : Same a b r.second s.second
  width : r.width = s.width
  seq : r.seq = s.seq
  previous : Same a b r.previous s.previous
  stamp : Same a b r.stamp s.stamp
  calculated : Same a b r.calculated s.calculated

structure Views (a b : Dictionary) (rs ss : List Entry) : Prop where
  length : (cursor rs).1 = (cursor ss).1
  prior : Same a b (cursor rs).2 (cursor ss).2
  query : ∀ {i j}, Same a b i j →
    Same a b (latest i rs) (latest j ss) ∧ Same a b (published i rs) (published j ss)

def Agreement (a b : Dictionary) (rs ss : List Entry) :=
  audit rs = audit ss ∧ Views a b rs ss

theorem start (left : a.Seeded) (right : b.Seeded) : Agreement a b [] [] := by
  have zero : Same a b 0 0 := ⟨[],left.1,right.1⟩
  exact ⟨rfl,rfl,zero,fun _ => ⟨zero,zero⟩⟩

-- The old rows can be different lengths. Only the two cursors and
-- lookup responses matter, even on a malformed candidate or stale CAS.
theorem decide_same (left : a.Seeded) (right : b.Seeded) (past : Views a b rs ss)
    (row : Pair a b r s) (guard : Same a b i j) :
    decision rs r i = decision ss s j := by
  have zero : Same a b 0 0 := ⟨[],left.1,right.1⟩
  have main : Same a b 1 1 := ⟨utf8 "main",left.2,right.2⟩
  simp only [Log.decision_eq,Log.evaluate,Log.observe,successor,Log.eligible,Log.parents,
    (past.query row.name).1.different row.expected,guard.different zero,guard.different row.next,
    row.seq,past.length,row.previous.compare past.prior,row.stamp.different zero,
    row.stamp.compare row.calculated,row.name.different zero,row.next.different zero,
    row.expected.different row.next,row.kind,row.name.compare main,row.expected.compare zero,
    row.first.compare zero,row.second.compare zero,row.width,(past.query row.next).2.compare row.next,
    row.first.compare row.expected,row.second.compare (past.query row.second).2]

theorem views (past : Views a b rs ss) (name : Same a b r.name s.name)
    (next : Same a b r.next s.next) (seq : r.seq = s.seq) (stamp : Same a b r.stamp s.stamp) :
    Views a b (r::rs) (s::ss) := by
  refine ⟨seq,stamp,?_⟩
  intro i j q
  obtain ⟨heads,seen⟩ := past.query q
  constructor
  · rw [latest,latest,q.compare name]
    split <;> assumption
  · rw [published,published,q.compare next]
    split <;> assumption

theorem advance (left : a.Seeded) (right : b.Seeded) (past : Agreement a b rs ss)
    (row : Pair a b r s) : Agreement a b (r::rs) (s::ss) := by
  have zero : Same a b 0 0 := ⟨[],left.1,right.1⟩
  refine ⟨?_,views past.2 row.name row.next row.seq row.stamp⟩
  rw [audit,audit,past.1,decide_same left right past.2 row zero]

end Tig.Numbered.Renaming
