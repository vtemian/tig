import ConflictFiles

namespace Tig.Preflight
open Numbered Publication

variable {dir : UInt32} {v : View} {name id other e : String} {g : Option String}
  {b pending : Batch} {changes : Changes} {t review : Trace} {key : String}

def Mismatch (dir : UInt32) (v : View) (id other : String) (g : Option String)
    (b : Batch) (changes : Changes) (t : Trace) :=
  ∃ pending key required, Planning.Candidate dir v id other b changes t pending key ∧
    g = some required ∧ required ≠ "" ∧ required ≠ key ∧
    ∃ dirty tree, Aligned dirty ∧
      let s : Snapshot := ⟨id,other,sortedByKey tree⟩
      key = address (snapshot s) ∧
      Planning.Named dir b t pending (Permit.slots dirty ++ [Grant.tip s]) key

theorem edit_check (passed : PatchDecision.Passed v name id) (agree : g = none ∨ g = some key)
    (s : Snapshot) :
    code v ⟨name,id,key⟩ s g = 0 ∨ code v ⟨name,id,key⟩ s g = 1 := by
  have ne : id.isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro blank
    have hex := passed.2.1
    rw [empty_expected blank] at hex
    contradiction
  rcases agree with rfl | rfl <;>
    simp [code,Numbered.status,Row.attach,current passed,ne] <;> split <;> simp

-- A conflict after a successful expected-ID check cannot come from
-- validation of the target. It must compare a different requested ID
-- to the exact snapshot staged by this edit.
theorem edit_rejection (passed : PatchDecision.Passed v name id) (valid : MergeDecision.valid g)
    (bad : EditDecision.Rejected dir v name id other g b changes t e) :
    Tig.status e = 1 ∨ (e = "conflict" ∧ Mismatch dir v id other g b changes t) := by
  rcases bad with prep | ⟨pending,key,required,built,rfl,diff,rfl⟩ |
    ⟨_,_,_,_,_,ready,denied⟩
  · exact .inl (Planning.preparation prep).2.2
  · refine .inr ⟨rfl,pending,key,required,built,rfl,?_,diff,built.named⟩
    intro blank
    subst required
    contradiction
  · rcases denied with ⟨_,_,rfl⟩ | ⟨_,target⟩ | ⟨s,_,choice⟩
    · exact .inl (by decide)
    · cases target with
      | failed fail => exact .inl (TraceFailure.target fail).2
    · have range := edit_check passed ready.2.1 s
      rcases choice with ⟨wrong,_⟩ | ⟨_,rfl⟩
      · omega
      · exact .inl (by decide)

-- The ordered trials are numbered before target review. The calculation
-- covers both numeric 0 and numeric 1, with any earlier permitted blobs.
theorem edit_code {row : Row} {s : Snapshot} {ms : List Permit.Layout}
    (names : Planning.Named dir b t pending ms row.next)
    (yes : Decided dir v pending row g review s)
    (a : Dictionary) (seed : a.Seeded) (covered : a.Covers v.rows.reverse)
    (prior : List Permit.Candidate) :
    let rs := entries (a.index seed) v.rows.reverse
    ∃ (d c : Dictionary) (sc : c.Seeded) (xs : List Trial),
      let checked := List.zipWith (Permit.ofTrial d) xs ms
      let e := ReviewFields.stamped (c.index sc) v row s
      let required := token (c.index sc) g
      a.Keeps d ∧ d.Keeps c ∧ c.Covers ((row,s)::v.rows.reverse) ∧
      Trial.Series dir b xs pending ∧ (xs.flatMap Trial.calls).Sublist t ∧
      xs.map Trial.raw = ms.map Permit.Layout.raw ∧
      pending = (Trial.additions xs).reverse ++ b ∧
      Grant.Tracks c prior (Planning.names (ms.map Permit.Layout.raw)) [] (prior ++ checked) ∧
      ReviewFields.Form dir pending review v row g c rs e required ∧
      audit rs = true ∧ checked.all (Permit.permitted e.next) = true ∧
      (prior.all (Permit.permitted e.next) = true →
        Permit.authorize rs e required (prior ++ checked) = code v row s g) := by
  intro rs
  obtain ⟨_,read,numbered⟩ := yes
  obtain ⟨raw,_,hash,_⟩ := read.success
  have ne : row.next ≠ "" := by
    intro blank
    have len := (address_length raw).symm.trans (congrArg String.length (hash.trans blank))
    exact (by decide : (64 : Nat) ≠ "".length) len
  obtain ⟨assigned,added,_⟩ := a.interned (utf8 row.next)
  obtain ⟨d,xs,grow,series,part,same,batch,allowed,tracked⟩ :=
    names _ (seed.grow added) prior
  have keep := added.trans grow
  have named := Dictionary.named (seed.grow keep) row.next ne ⟨_,grow _ _ assigned⟩
  have all : d.Covers v.rows.reverse := by
    intro s mem
    obtain ⟨n,h⟩ := covered s mem
    exact ⟨n,keep _ _ h⟩
  obtain ⟨c,sc,later,cover,form,auditOk,_,accept⟩ := numbered d (seed.grow keep) all
  rw [Dictionary.stable later named] at allowed
  refine ⟨d,c,sc,xs,keep,later,cover,series,part,same,batch,
    fun x further => tracked x (later.trans further),?_⟩
  have old : rs = entries (d.index (seed.grow keep)) v.rows.reverse :=
    Dictionary.entries_kept seed keep covered
  rw [old]
  exact ⟨form,auditOk,allowed,fun prev =>
    accept _ (by rw [List.all_append]; exact Bool.and_eq_true_iff.mpr ⟨prev,allowed⟩)⟩

end Tig.Preflight
