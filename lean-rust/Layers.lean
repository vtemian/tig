import Logical

namespace Tig.Numbered.Layers
open Graph

-- Presence on disk is separate from the codec. A later image can
-- decode new objects without making them available in the old store.
abbrev Available := Nat → Bool
def Backed (has : Available) (db : Db) :=
  ∀ i, db i ≠ 0 → db i = i ∧ has i = true

def Valid (has : Available) (c : Codec) (db : Db) := Backed has db ∧ Well c db

def overlay (db : Db) (selected : Nat → Bool) : Db :=
  fun i => if selected i then i else db i

theorem keeps {has db} (ok : Backed has db) (selected) : Grows db (overlay db selected) := by
  intro i hit
  simp [overlay,(ok i hit).1]

theorem overlay_valid {has c db} (valid : Valid has c db) {selected}
    (accept : ∀ i, selected i = true → has i = true ∧ Object c db i i) :
    Valid has c (overlay db selected) := by
  have grow := keeps valid.1 selected
  have each (i) (nz : overlay db selected i ≠ 0) :
      (overlay db selected i = i ∧ has i = true) ∧ Object c db i (overlay db selected i) := by
    unfold overlay at nz ⊢
    split at nz
    · next yes =>
      rw [if_pos yes]
      exact ⟨⟨rfl,(accept i yes).1⟩,(accept i yes).2⟩
    · next no =>
      rw [if_neg no]
      exact ⟨valid.1 i nz,valid.2 i nz⟩
  exact ⟨fun i h => (each i h).1,fun i h => (each i h).2.lift grow⟩

def test (has : Available) (c : Codec) (db : Db) (t i : Nat) :=
  has i && kind c i == t && Graph.check c db i i != 0

def add (has : Available) (c : Codec) (db : Db) (t : Nat) := overlay db (test has c db t)

theorem add_valid {has c db} (ok : Valid has c db) (t) :
    Valid has c (add has c db t) := by
  apply overlay_valid ok
  intro i yes
  simp [test] at yes
  exact ⟨yes.1.1,sound yes.2⟩

theorem included {has c db t i} (ok : Backed has db) (file : has i = true)
    (tag : kind c i = t) (obj : Object c db i i) : add has c db t i = i := by
  have checked := admissible (fun h => (ok i h).1) obj
  simp [add,overlay,test,checked,tag,file]

def empty : Db := fun _ => 0
def blobs (has : Available) (c : Codec) := add has c empty 1
def parts (has : Available) (c : Codec) := add has c (blobs has c) 2

theorem blank (has c) : Valid has c empty := by simp [Valid,Backed,Well,empty]
theorem blob_index (has c) : Valid has c (blobs has c) := add_valid (blank has c) _
theorem bucket_index (has c) : Valid has c (parts has c) := add_valid (blob_index has c) _
theorem keep_blobs (has c) : Grows (blobs has c) (parts has c) := keeps (blob_index has c).1 _

def occurs (i : Nat) (rs : List Entry) := rs.any (fun r => i == r.next)

def index (has : Available) (c : Codec) (rs : List Entry) :=
  overlay (parts has c) (fun i => occurs i rs)

theorem keep_parts (has c rs) : Grows (parts has c) (index has c rs) :=
  keeps (bucket_index has c).1 _

theorem membership (has c rs i) :
    (occurs i rs = true → index has c rs i = i) ∧
    (kind c (index has c rs i) = 3 → occurs i rs = true) := by
  constructor
  · intro yes
    simp [index,overlay,yes]
  · intro snapshot
    by_cases hit : occurs i rs = true
    · exact hit
    simp only [index,overlay,if_neg hit,parts,blobs,add] at snapshot
    split at snapshot
    · next bucket =>
      simp [test] at bucket
      have := bucket.1.2
      omega
    · split at snapshot
      · next blob =>
        simp [test] at blob
        have := blob.1.2
        omega
      · simp [empty,kind] at snapshot

theorem indexed {has c rs}
    (roots : ∀ i, occurs i rs = true → has i = true ∧ Object c (parts has c) i i) :
    Valid has c (index has c rs) := overlay_valid (bucket_index has c) roots

-- Exact even for duplicate rows, arbitrary unrelated files, and
-- previously published snapshots that no longer head a branch.
theorem exact_roots {has c rs}
    (roots : ∀ i, occurs i rs = true → kind c i = 3) (i) :
    kind c (index has c rs i) = 3 ↔ ∃ e ∈ rs, e.next = i := by
  have listed : occurs i rs = true ↔ ∃ e ∈ rs, e.next = i := by
    simp only [occurs,List.any_eq_true,beq_iff_eq]
    exact exists_congr fun e => and_congr_right fun _ => eq_comm
  rw [← listed]
  refine ⟨(membership _ _ _ _).2,fun yes => ?_⟩
  rw [(membership has c rs i).1 yes]
  exact roots i yes

-- A physical, well-formed empty snapshot left by a failed publication.
-- Its address is correct and its row is admissible, but it is invisible.
private def orphan : Codec := ⟨id,fun _ => { kind := 3 }⟩
#guard Graph.check orphan empty 7 7 == 2
#guard index (· == 7) orphan [] 7 == 0

end Tig.Numbered.Layers
