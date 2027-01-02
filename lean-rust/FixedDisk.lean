import FixedApproval

namespace Tig.Tx
open Numbered WireFrame Continuity

variable {dir : UInt32} {load approval t : Trace} {p : Proposal} {front : Bytes}
  {a b space : Dictionary} {seed : a.Seeded} {sb : b.Seeded}
  {xs : List Trial} {ms : List Permit.Layout} {f g : Probe.Files} {ids : List Nat}

def Cache (dir : UInt32) (load : Trace) (v : View) (a : Dictionary) (seed : a.Seeded)
    (ids : List Nat) :=
  let rows := v.rows.map Prod.fst
  let stamp := utf8 (lastSeal "" rows)
  let rs := entries (a.index seed) v.rows.reverse
  (∃ table, WireCache.Cached a dir [] rs table ids load) ∧
  Replayed a a (written rows).reverse stamp rs stamp ids

def baseDB (space : Dictionary) (f g : Probe.Files) (rs : List Entry) :=
  Layers.index (space.available f) (space.codec g) rs

def Applied (space : Dictionary) (g : Probe.Files) (hash : Disk.Seal)
    (base : Graph.Db) (rs : List Entry) (e : Entry) (guard : Nat) (batch : List Permit.Candidate) :=
  let c := space.codec g
  let d : Disk.Image := ⟨base,rs,cursor rs⟩
  ∃ db, Layers.Backed (space.available g) db ∧ Grant.Prepared c base batch db ∧
    Disk.Proposed c hash d db e guard ∧ Disk.Ready c hash (Disk.durable d db e)

def Projected (b : Dictionary) (f g : Probe.Files) (rs : List Entry) (ids : List Nat)
    (e : Entry) (guard : Nat) (batch : List Permit.Candidate) :=
  ∃ space, b.Respects space ∧ WireCache.Recovered space f g rs ids b.sealOf ∧
    Applied space g b.sealOf (baseDB space f g rs) rs e guard batch

-- Recover the prior rows with their actual cache misses, but compute
-- all seals using the table fixed at authorization, even after extension.
theorem Fixed.recover (h : Fixed dir front a seed t approval p xs ms b sb)
    (cache : Cache dir load p.prior a seed ids) (stable : Probe.Stable dir f load)
    (grow : Extends f g) (keep : b.Keeps space) (graph : space.CoversGraph f p.prior.log) :
    WireCache.Recovered space f g (entries (a.index seed) p.prior.rows.reverse) ids b.sealOf := by
  obtain ⟨⟨_,read⟩,replayed⟩ := cache
  exact WireCache.reconstructed_index seed replayed read stable grow
    (Dictionary.respects (h.keep.trans keep)) (fun _ live => graph.seen (Power.listed_iff.mp live))
    (fun e mem => WireSeals.published h.extended e (.tail _ mem))

private theorem parent {s i} (hit : b.lookup (utf8 s) = some i) (seed : b.Seeded)
    (keep : b.Keeps space) : space.parentID s = i := by
  unfold Dictionary.parentID
  split
  · next blank =>
    rw [empty_expected blank] at hit
    exact Option.some.inj (seed.1.symm.trans hit)
  · next ne =>
    have name := Dictionary.named seed s (by rintro rfl; contradiction) ⟨_,hit⟩
    rw [← Dictionary.stable keep name]
    exact Option.some.inj (name.assigned.1.symm.trans hit)

theorem Fixed.target (h : Fixed dir front a seed t approval p xs ms b sb)
    (keep : b.Keeps space) (auth : Authenticated g p.row.next p.target) {db}
    (hit : Grant.Present space db p.row.next) :
    let e := Permit.entry (b.index sb) p
    Disk.target (space.codec g) db e.next = Log.target e := by
  obtain ⟨_,_,next,left,right,kind,width,_⟩ := Permit.fields sb p h.cover
  have name := Dictionary.named sb p.row.next (fun eq => h.extended.present (by rw [eq]; rfl))
    ⟨_,next⟩
  have src : space.Source g p.row.next (snapshot p.target) :=
    ⟨name.keep keep,auth.2.1,auth.1⟩
  have obs := (Grant.observed src auth.2.2 (Extends.refl _) hit).1
  have eq := (Dictionary.stable keep name).symm.trans (Option.some.inj (name.assigned.1.symm.trans next))
  rw [eq,parent left sb keep,parent right sb keep,← kind,← width] at obs
  exact obs

theorem Fixed.apply {base db} (h : Fixed dir front a seed t approval p xs ms b sb)
    (keep : b.Keeps space) (auth : Authenticated g p.row.next p.target)
    (old : Disk.Consistent (space.codec g) b.sealOf ⟨base,entries (a.index seed) p.prior.rows.reverse,
      cursor (entries (a.index seed) p.prior.rows.reverse)⟩)
    (backed : Layers.Backed (space.available g) db)
    (ready : Grant.Prepared (space.codec g) base (candidates space xs ms) db)
    (hit : Grant.Present space db p.row.next) :
    Applied space g b.sealOf base (entries (a.index seed) p.prior.rows.reverse)
      (Permit.entry (b.index sb) p) (token (b.index sb) p.guardID) (candidates b xs ms) := by
  rw [candidates_kept h.trials h.names keep] at ready
  have target := h.target keep auth hit
  have digest := WireSeals.published h.extended _ (.head _)
  have grant := (Grant.authorize_eq old.tail _ _ _).trans h.permit
  exact ⟨db,backed,ready,Grant.proposal ready target digest grant,
    Grant.transact old ready target digest grant⟩

end Tig.Tx
