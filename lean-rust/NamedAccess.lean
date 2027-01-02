import Families
import Contents
import Observations
import Reachable

namespace Tig.Numbered.Access

-- Every Dictionary carries the two directions of lookup faithfulness.
-- Keeps therefore also transports the dictionary invariant.
theorem extend_index (a : Dictionary) (key : Bytes) :
    a.Keeps (a.intern key).2 := (a.interned key).2.1

theorem grow_both {a b c : Dictionary} (first : a.Keeps b) (second : b.Keeps c) :
    a.Keeps c := first.trans second

inductive Targeted (a : Dictionary) (d : UInt32) (batch : Batch) (id : String) :
    Trace → Result Log.Target → Prop where
  | failed {t e} : Probe.Decoded d batch id readSnapshot t (.error e) →
      Targeted a d batch id t (.error e)
  | read {t s i j} : Probe.Decoded d batch id readSnapshot t (.ok s) →
      a.lookup (utf8 s.first) = some i → a.lookup (utf8 s.second) = some j →
      Targeted a d batch id t (.ok (3,i,j,s.tree.length))

theorem retarget {a b : Dictionary} {d batch id t out} (keep : a.Keeps b)
    (h : Targeted a d batch id t out) : Targeted b d batch id t out := by
  cases h with
  | failed read => exact .failed read
  | read r first second => exact .read r (keep _ _ first) (keep _ _ second)

theorem Targeted.walk {a d batch id t out} (h : Targeted a d batch id t out) :
    Probe.Walk d t := by
  cases h with
  | failed read | read read => exact read.walk

-- Project a real successful snapshot load, interning both parents in
-- order. An empty parent uses the same lookup as any other name.
theorem target (a : Dictionary) {d batch id t s}
    (h : Script.Runs ((loadSnapshot batch id).run d) t (.ok s)) :
    ∃ b i j, a.Keeps b ∧ Targeted b d batch id t (.ok (3,i,j,s.tree.length)) := by
  let b := (a.intern (utf8 s.first)).2
  obtain ⟨first,ab,_⟩ := a.interned (utf8 s.first)
  obtain ⟨second,bc,_⟩ := b.interned (utf8 s.second)
  exact ⟨_,_,_,ab.trans bc,.read (Probe.decoded h) (bc _ _ first) second⟩

-- Compare the token in an extended dictionary to the ORIGINAL rows.
-- In particular, index zero can never witness publication.
theorem published_name {a b : Dictionary} (seed : a.Seeded) {bs id i} (all : a.Covers bs)
    (keep : a.Keeps b) (hit : b.lookup (utf8 id) = some i) :
    published i (entries (a.index seed) bs) ≠ 0 ↔ seen (history bs) id = true := by
  constructor
  · intro known
    have nonzero := (Log.found.mp known).1
    have num : i = (b.index (seed.grow keep)).id id := by
      cases i with
      | zero => contradiction
      | succ n => simp [Dictionary.index,Dictionary.code,hit]
    rw [Dictionary.entries_kept seed keep all,num,published_exact] at known
    split at known
    · assumption
    · contradiction
  · intro present
    obtain ⟨n,named,known⟩ := Continuity.locate seed (id := id) (rest := []) all
      (by simpa using present) rfl
    cases Option.some.inj ((keep _ _ named).symm.trans hit)
    exact known

def Root (rs : List Entry) (i : Nat) (d : UInt32) (id : String) (t : Trace)
    (out : Result Snapshot) :=
  (published i rs = 0 ∧ t = [] ∧ out = .error "unpublished snapshot") ∨
  (published i rs ≠ 0 ∧ Probe.Decoded d [] id readSnapshot t out)

def Looked (rs : List Entry) (i : Nat) (d : UInt32) (id q : String) (t : Trace)
    (out : Result Bytes) :=
  (∃ e, Root rs i d id t (.error e) ∧ out = .error e) ∨
  ∃ x y s, t = x ++ y ∧ Root rs i d id x (.ok s) ∧ Lookup.Searched d [] s.tree q y out

def Identified (a : Dictionary) (id : String) (i : Nat) :=
  ∃ b, a.Keeps b ∧ b.lookup (utf8 id) = some i

theorem root {a : Dictionary} (seed : a.Seeded) {bs d id t out} (all : a.Covers bs)
    (h : Lookup.Root d [] (history bs) id t out) :
    ∃ i, Identified a id i ∧ Root (entries (a.index seed) bs) i d id t out := by
  obtain ⟨hit,keep,_⟩ := a.interned (utf8 id)
  have link := published_name seed all keep hit
  refine ⟨_,⟨_,keep,hit⟩,?_⟩
  cases h with
  | absent no =>
    exact .inl ⟨Classical.byContradiction fun yes => (Bool.eq_false_iff.mp no) (link.mp yes),rfl,rfl⟩
  | read yes r => exact .inr ⟨link.mpr yes,r⟩

theorem load {a : Dictionary} (seed : a.Seeded) {v : View} {d id t out}
    (all : a.Covers v.rows.reverse) (h : Script.Runs ((v.root id).run d) t out) :
    ∃ i, Identified a id i ∧ Root (entries (a.index seed) v.rows.reverse) i d id t out :=
  root seed all (Lookup.root h)

theorem cat {a : Dictionary} (seed : a.Seeded) {v : View} {d id q t out}
    (all : a.Covers v.rows.reverse) (h : Script.Runs ((v.cat id q).run d) t out) :
    ∃ i, Identified a id i ∧ Looked (entries (a.index seed) v.rows.reverse) i d id q t out := by
  cases Lookup.cat h with
  | failed r =>
    obtain ⟨i,name,start⟩ := root seed all r
    exact ⟨i,name,.inl ⟨_,start,rfl⟩⟩
  | read r s =>
    obtain ⟨i,name,start⟩ := root seed all r
    exact ⟨i,name,.inr ⟨_,_,_,rfl,start,s⟩⟩

end Tig.Numbered.Access
