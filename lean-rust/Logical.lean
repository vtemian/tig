import Permit

namespace Tig.Numbered.Graph
open Dictionary

-- The numeric graph of proofs/Graph.antt. The check is the same row
-- decision used in Permit.authorize. Kind zero means a missing binding.
abbrev Db := Nat → Nat

structure Codec where
  digest : Nat → Nat
  info : Nat → Info

def kind (c : Codec) (b : Nat) := if b = 0 then 0 else (c.info b).kind

def read (c : Codec) (db : Db) (x : Key) : Edge :=
  (x.1,kind c (db x.2),(c.info (db x.2)).tag)

def candidate (c : Codec) (db : Db) (k b : Nat) : Permit.Candidate :=
  ⟨k,c.digest b,db k,b,kind c b,(c.info b).tag,(c.info b).children.map (read c db)⟩

def check (c : Codec) (db : Db) (k b : Nat) := Permit.row (candidate c db k b)

def Object (c : Codec) (db : Db) (k b : Nat) :=
  k ≠ 0 ∧ k = c.digest b ∧ shape (kind c b) (c.info b).children.length = true ∧
  ∀ x ∈ (c.info b).children, db x.2 ≠ 0 ∧ link (kind c b) (c.info b).tag (read c db x) = true

def Well (c : Codec) (db : Db) := ∀ i, db i ≠ 0 → Object c db i (db i)
def Grows (old new : Db) := ∀ i, old i ≠ 0 → new i = old i

theorem bucket {s xs} (ok : List.all xs (link 2 s) = true) :
    ∀ x ∈ xs, x.1 = s ∧ x.2.1 = 1 := by simpa [List.all_eq_true,link] using ok

theorem tree {s xs} (ok : List.all xs (link 3 s) = true) :
    ∀ x ∈ xs, x.2.1 = 2 ∧ x.1 = x.2.2 := by simpa [List.all_eq_true,link] using ok

theorem accepted {x} (ok : Permit.row x ≠ 0) :
    x.key = x.calculated ∧ x.key ≠ 0 ∧ x.proposed ≠ 0 ∧
    shape x.kind x.edges.length = true ∧ x.edges.all (link x.kind x.tag) = true ∧
    Storage.stage x.key x.calculated x.prior x.proposed ≠ 0 := by
  unfold Permit.row at ok
  split at ok
  · next valid =>
    rw [Bool.and_eq_true] at valid
    obtain ⟨s,l⟩ := valid
    refine ⟨?_,?_,?_,s,l,ok⟩
    · apply Classical.byContradiction
      intro diff
      simp [Storage.stage,diff] at ok
    · intro zero; simp [Storage.stage,zero] at ok
    · intro zero; simp [Storage.stage,zero] at ok
  · contradiction

theorem sound {c db i b} (ok : check c db i b ≠ 0) : Object c db i b := by
  obtain ⟨digest,nz,_,sz,links,_⟩ := accepted ok
  refine ⟨nz,digest,by simpa [candidate] using sz,?_⟩
  intro x mem
  have good := List.all_eq_true.mp links (read c db x) (List.mem_map_of_mem mem)
  refine ⟨?_,good⟩
  intro gone
  simp [candidate,read,gone,link,kind] at good

theorem scan {c db} (ok : ∀ i, db i ≠ 0 → check c db i (db i) = 1) : Well c db :=
  fun i hit => sound (by rw [ok i hit]; decide)

theorem Object.lift {c old new k b} (h : Object c old k b) (grow : Grows old new) :
    Object c new k b := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun x mem => ?_⟩
  have earlier := h.2.2.2 x mem
  simpa only [read,grow _ earlier.1] using earlier

theorem Object.test {c db k b} (h : Object c db k b) :
    check c db k b = Storage.stage k (c.digest b) (db k) b := by
  have links : ((c.info b).children.map (read c db)).all (link (kind c b) (c.info b).tag) = true :=
    List.all_eq_true.mpr (List.forall_mem_map.mpr fun x mem => (h.2.2.2 x mem).2)
  simp [check,Permit.row,candidate,h.2.2.1,links]

theorem admissible {c db i} (diagonal : db i ≠ 0 → db i = i) (h : Object c db i i) :
    check c db i i ≠ 0 := by
  rw [h.test,← h.2.1]
  by_cases empty : db i = 0
  · simp [Storage.stage,h.1,empty]
  · simp [Storage.stage,h.1,diagonal empty]

theorem rescan {c db} (good : Well c db) (i) (nz : db i ≠ 0) : check c db i (db i) = 1 := by
  have h := good i nz
  rw [h.test,← h.2.1]
  simp [Storage.stage,h.1,nz]

def write (c : Codec) (db : Db) (k b : Nat) : Db := Storage.install db k (c.digest b) b

theorem extend (c db k b) : Grows db (write c db k b) := Storage.preserves db k _ b

theorem other (db : Db) (k hash body i) (diff : i ≠ k) :
    Storage.install db k hash body i = db i := by simp [Storage.install,diff]

theorem write_well {c db k b} (well : Well c db) (ok : check c db k b ≠ 0) :
    Well c (write c db k b) := by
  intro i hit
  apply Object.lift _ (extend c db k b)
  by_cases eq : i = k
  · subst i
    have result : write c db k b k = b := Storage.lookup db k _ b (accepted ok).2.2.2.2.2
    rw [result]
    exact sound ok
  · unfold write at hit ⊢
    rw [other db k _ _ i eq] at hit ⊢
    exact well i hit

inductive Writes (c : Codec) (next : Nat) (old : Db) : Db → Prop where
  | empty : Writes c next old old
  | put {db k b} : Writes c next old db → check c db k b ≠ 0 →
      (kind c b = 3 → k = next) → Writes c next old (write c db k b)

theorem batch {c next old new} (steps : Writes c next old new) (well : Well c old) :
    Well c new ∧ Grows old new := by
  induction steps with
  | empty => exact ⟨well,fun _ _ => rfl⟩
  | @put db k b _ ok _ ih =>
    refine ⟨write_well ih.1 ok,fun i oldHit => ?_⟩
    have keep := ih.2 i oldHit
    exact (extend c db k b i (keep ▸ oldHit)).trans keep

theorem previous {c next old new} (steps : Writes c next old new) {i}
    (diff : i ≠ next) (snap : kind c (new i) = 3) : kind c (old i) = 3 := by
  induction steps with
  | empty => exact snap
  | @put db k b _ ok tip ih =>
    by_cases eq : i = k
    · subst i
      have result : write c db k b k = b := Storage.lookup db k _ b (accepted ok).2.2.2.2.2
      rw [result] at snap
      exact False.elim (diff (tip snap))
    · unfold write at snap
      rw [other db k _ _ i eq] at snap
      exact ih snap

end Tig.Numbered.Graph
