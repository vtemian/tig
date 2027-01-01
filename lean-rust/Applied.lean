import BothImages
import TreePrefix

namespace Tig.Numbered.Grant
open Graph Dictionary

def listed (rs : List Entry) : Db := fun i => if Layers.occurs i rs then i else 0

theorem restricted (c : Codec) (rs : List Entry) (i : Nat) :
    (Layers.occurs i rs = true → listed rs i = i) ∧
    (kind c (listed rs i) = 3 → Layers.occurs i rs = true) := by
  by_cases hit : Layers.occurs i rs = true <;> simp [listed,hit,kind]

theorem observed {a : Dictionary} {f g db id raw s}
    (src : a.Source f id raw) (read : readSnapshot raw = .ok s)
    (grow : Extends f g) (hit : Present a db id) :
    Disk.target (a.codec g) db (a.code id) =
      (3,a.parentID s.first,a.parentID s.second,s.tree.length) ∧
    kind (a.codec g) (db (a.code id)) = 3 := by
  have decoded : a.info g (a.code id) = a.snapshotInfo s := by
    rw [src.info grow,decode,read]
  unfold Present at hit
  simp [Disk.target,kind,hit,(src.realize grow).1,codec,decoded,snapshotInfo,children]

-- This includes the empty journal used at init. The index may
-- already contain physical blobs and buckets left by a failed init.
theorem consistent {a : Dictionary} (seed : a.Seeded) {f g} {v : View}
    (cover : a.Covers v.rows.reverse) (graph : a.CoversGraph f v.log)
    (ground : Grounded f v.rows) (grow : Extends f g) :
    let d := a.disk seed f g v
    Layers.Backed (a.available f) d.db ∧ Disk.Consistent (a.codec g) a.sealOf d := by
  let rs := entries (a.index seed) v.rows.reverse
  let c := a.codec g
  let db := Layers.index (a.available f) c rs
  have source (i) (hit : Layers.occurs i rs = true) :
      ∃ e ∈ v.log, a.code e.next = i := by
    obtain ⟨entry,h,eq⟩ := List.any_eq_true.mp hit
    have mem : i ∈ rs.map Entry.next := List.mem_map.mpr ⟨entry,h,(beq_iff_eq.mp eq).symm⟩
    unfold rs at mem
    rw [next_codes seed] at mem
    exact List.mem_map.mp mem
  have usable (i) (hit : Layers.occurs i rs = true) :
      a.available f i = true ∧ Graph.Object c (Layers.parts (a.available f) c) i i := by
    obtain ⟨e,h,rfl⟩ := source i hit
    exact ((graph e h).indexed grow).2
  have valid := Layers.indexed usable
  have bound : Log.Bound (Disk.target c db) rs := by
    apply observations seed cover (fun p h => ground p (List.mem_reverse.mp h)) grow
    intro e mem
    exact (Layers.membership _ _ _ _).1 (List.any_eq_true.mpr ⟨e,mem,beq_self_eq_true _⟩)
  refine ⟨valid.1,valid.2,bound,rows_sealed seed cover,?_,?_,anchored seed cover⟩
  · exact (audit_exact (a.index seed) _).trans v.checked
  · intro i snap
    obtain ⟨e,h,rfl⟩ := source i ((Layers.membership _ _ _ _).2 snap)
    have seen : Tig.seen v.log e.next = true := List.any_eq_true.mpr ⟨e,h,beq_self_eq_true _⟩
    change published _ (entries (a.index seed) v.rows.reverse) ≠ 0
    rw [(published_iff a seed v _).mpr seen]
    exact (a.index seed).positive _

def Applied (a : Dictionary) (seed : a.Seeded) (f : Probe.Files) (p : Proposal)
    (batch : List Permit.Candidate) (new : Db) :=
  let g := overlay f p.batch
  let c := a.codec g
  let d := a.disk seed f g p.prior
  let e := Permit.entry (a.index seed) p
  let guard := token (a.index seed) p.guardID
  Disk.Consistent c a.sealOf d ∧ Prepared c d.db batch new ∧
    authorize d e guard batch = 1 ∧ Disk.Proposed c a.sealOf d new e guard ∧
    Disk.Ready c a.sealOf (Disk.durable d new e)

theorem applied {a : Dictionary} (seed : a.Seeded) {f p batch new}
    (ok : Admitted f p) (cover : a.Covers p.nextView.rows.reverse)
    (graph : a.CoversGraph f p.prior.log)
    (made : Prepared (a.codec (overlay f p.batch))
      (a.disk seed f (overlay f p.batch) p.prior).db batch new)
    (hit : Present a new p.row.next)
    (approved : Permit.authorize (entries (a.index seed) p.prior.rows.reverse)
      (Permit.entry (a.index seed) p) (token (a.index seed) p.guardID) batch = 1) :
    Applied a seed f p batch new := by
  have all : a.Covers ((p.row,p.target)::p.prior.rows.reverse) := by
    simpa [Proposal.nextView] using cover
  have past : a.Covers p.prior.rows.reverse := fun s h => all s (by simp [symbols,h])
  have old := (consistent seed past graph ok.2.1 (ok.1.fresh.preserves (List.Subset.refl _))).2
  have src : a.Source (overlay f p.batch) p.row.next (snapshot p.target) :=
    ⟨all p.row.next (by simp [symbols,bindEvent,Row.attach]),ok.1.target.2.1,ok.1.target.1⟩
  have target := (observed src ok.1.target.2.2 (Extends.refl _) hit).1
  let i := a.index seed
  have parents (s : String) : a.parentID s = token i (if s.isEmpty then none else some s) := by
    unfold parentID
    split <;> rfl
  have bound : Disk.target (a.codec (overlay f p.batch)) new (Permit.entry i p).next =
      Log.target (Permit.entry i p) := by
    rw [parents,parents] at target
    exact target
  have hashes := rows_sealed seed cover
  rw [Permit.extended_rows] at hashes
  have digest := hashes _ (.head _)
  have allow := (authorize_eq old.tail (Permit.entry i p) (token i p.guardID) batch).trans approved
  exact ⟨old,made,allow,proposal made bound digest allow,transact old made bound digest allow⟩

end Tig.Numbered.Grant
