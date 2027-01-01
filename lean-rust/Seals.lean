import Checked
import Disk

namespace Tig.Numbered.Dictionary

-- Reconstruct the event preimage from the numeric fields alone.
-- The prior seal, name, expected ID and next ID are all length-framed.
def bytesOf (a : Dictionary) (n : Nat) : Bytes := (a.names[n]?).getD []

def sealOf (a : Dictionary) : Disk.Seal := fun prev name expected next =>
  let body := field (a.bytesOf prev) ++ (field (a.bytesOf name) ++
    (field (a.bytesOf expected) ++ field (a.bytesOf next)))
  (a.lookup (utf8 (address (tagged "event" body)))).getD 0

theorem spelling {a : Dictionary} {s : String} {i} (hit : a.lookup (utf8 s) = some i) :
    a.bytesOf i = utf8 s := by simp [bytesOf,(a.faithful _ _).mp hit]

theorem optional {a : Dictionary} (seed : a.Seeded) (s : String)
    (all : ∀ t ∈ (if s.isEmpty then none else some s).toList, a.Named t) :
    a.lookup (utf8 s) = some (token (a.index seed) (if s.isEmpty then none else some s)) := by
  split
  · next blank => rw [empty_expected blank]; exact seed.1
  · next existsKey => exact (all s (by simp [existsKey])).assigned.1

theorem sealed_row {a : Dictionary} (seed : a.Seeded) {b bs} (all : a.Covers (b::bs)) :
    let prior := lastSeal "" (bs.reverse.map Prod.fst)
    let e := number (a.index seed) (entries (a.index seed) bs) (bindEvent b)
      b.2.tree.length (b.1.seal prior)
    Disk.digest a.sealOf e = e.calculated ∧
      a.lookup (utf8 (b.1.seal prior)) = some e.stamp := by
  have tail : a.Covers bs := fun t h => all t (by simp [symbols,h])
  have prev := spelling (Permit.frame seed tail).2
  have name : a.bytesOf ((a.index seed).id b.1.name) = utf8 b.1.name :=
    spelling (all b.1.name (by simp [symbols,bindEvent,Row.attach])).assigned.1
  have next : a.bytesOf ((a.index seed).id b.1.next) = utf8 b.1.next :=
    spelling (all b.1.next (by simp [symbols,bindEvent,Row.attach])).assigned.1
  have expected := spelling (optional seed b.1.expected (fun t h =>
    all t (by simp [symbols,bindEvent,Row.attach,h])))
  have stamp := (all (b.1.seal (lastSeal "" (bs.reverse.map Prod.fst))) (by simp [symbols])).assigned.1
  refine ⟨?_,stamp⟩
  simp only [Disk.digest,sealOf,number,bindEvent,Row.attach,prev,expected,name,next]
  exact congrArg (fun x : Option Nat => x.getD 0) stamp

theorem rows_sealed {a : Dictionary} (seed : a.Seeded) {bs} (all : a.Covers bs) :
    Disk.Digests a.sealOf (entries (a.index seed) bs) := by
  induction bs with
  | nil => simp [Disk.Digests,entries]
  | cons b bs ih =>
    rw [entries]
    exact List.forall_mem_cons.mpr ⟨(sealed_row seed all).1.symm,
      ih (fun s h => all s (by simp [symbols,h]))⟩

theorem digests {f v} (read : Probe.inspect f openView = .ok v)
    (a : Dictionary) (seed : a.Seeded) :
    ∃ (d : Dictionary) (good : d.Seeded), a.Keeps d ∧
      ∀ b, d.Keeps b → Disk.Digests b.sealOf (entries (d.index good) v.rows.reverse) := by
  obtain ⟨good,old,rows,_,stableRows⟩ := opened read a seed
  refine ⟨_,good,old,fun b later => ?_⟩
  rw [stableRows b later]
  exact rows_sealed _ (fun s h => (rows s h).keep later)

theorem published_seals {p f} (ok : Admitted f p) (a : Dictionary) (seed : a.Seeded) :
    ∃ (d : Dictionary) (good : d.Seeded), a.Keeps d ∧
      let i := d.index good
      ∀ b, d.Keeps b → Disk.Digests b.sealOf (Permit.entry i p :: entries i p.prior.rows.reverse) := by
  obtain ⟨d,good,old,all⟩ := digests (Permit.reopen ok) a seed
  refine ⟨d,good,old,?_⟩
  rw [Permit.extended_rows] at all
  exact all

end Tig.Numbered.Dictionary
