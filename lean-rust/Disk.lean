import Logical
import Observations

namespace Tig.Numbered.Disk
open Graph

-- Disk.antt uses one decoding table and one hash function across
-- all observations, including reads of old targets after a commit.
structure Image where
  db : Db
  rows : List Entry
  marker : Log.Cursor

abbrev Seal := Nat → Nat → Nat → Nat → Nat
def digest (hash : Seal) (e : Entry) := hash e.previous e.name e.expected e.next
def Digests (hash : Seal) (rs : List Entry) := ∀ e ∈ rs, e.calculated = digest hash e

def target (c : Codec) (db : Db) (i : Nat) : Log.Target :=
  let m := c.info (db i)
  (kind c (db i),m.parents.1,m.parents.2,m.children.length)

def Known (c : Codec) (db : Db) (rs : List Entry) :=
  ∀ i, kind c (db i) = 3 → published i rs ≠ 0

structure Consistent (c : Codec) (hash : Seal) (d : Image) : Prop where
  well : Well c d.db
  bound : Log.Bound (target c d.db) d.rows
  digests : Digests hash d.rows
  replay : audit d.rows = true
  known : Known c d.db d.rows
  tail : cursor d.rows = d.marker

def Ready (c : Codec) (hash : Seal) (d : Image) := Consistent c hash d ∧ d.marker.1 ≠ 0

def blank : Image := ⟨fun _ => 0,[],(0,0)⟩

theorem start (c hash) : Consistent c hash blank := by
  constructor <;> simp [Well,blank,Log.Bound,Digests,audit,Known,kind,cursor]

def Exact (c : Codec) (db : Db) (ids : List Nat) :=
  ∀ i, kind c (db i) = 3 ↔ i ∈ ids

def Passes (c : Codec) (d : Image) (ids : List Nat) :=
  (∀ i, d.db i ≠ 0 → Graph.check c d.db i (d.db i) = 1) ∧
  Log.recover d.marker d.rows ids = true

theorem sound {c hash d ids} (bound : Log.Bound (target c d.db) d.rows)
    (hashes : Digests hash d.rows) (exactIDs : Exact c d.db ids) (ok : Passes c d ids) :
    Ready c hash d := by
  obtain ⟨replay,covered,tail,nz⟩ := Log.checked.mp ok.2
  exact ⟨⟨scan ok.1,bound,hashes,replay,fun i snap =>
    bne_iff_ne.mp (List.all_eq_true.mp covered i ((exactIDs i).mp snap)),tail⟩,nz⟩

theorem restart {c hash d ids} (ready : Ready c hash d) (exactIDs : Exact c d.db ids) :
    Passes c d ids := by
  refine ⟨rescan ready.1.well,Log.checked.mpr ⟨ready.1.replay,?_,ready.1.tail,ready.2⟩⟩
  exact List.all_eq_true.mpr fun i h => bne_iff_ne.mpr (ready.1.known i ((exactIDs i).mpr h))

theorem bound_after {c old new rs} (bound : Log.Bound (target c old) rs)
    (ok : audit rs = true) (grow : Grows old new) :
    Log.Bound (target c new) rs := by
  induction rs with
  | nil => simp [Log.Bound]
  | cons e rs ih =>
    obtain ⟨step,past⟩ := Log.split_row ok
    have oldRow := bound e (.head _)
    have snap := (Log.snapshot (Log.accepted step).2.2.1).2.2.2.1
    have occupied : old e.next ≠ 0 := by
      intro absent
      have tag : kind c (old e.next) = e.kind := congrArg Prod.fst oldRow
      simp [absent,kind,snap] at tag
    intro x h
    rcases List.mem_cons.mp h with rfl | earlier
    · simpa only [target,grow _ occupied] using oldRow
    · exact ih (fun r mem => bound r (.tail _ mem)) past x earlier

structure Proposed (c : Codec) (hash : Seal) (d : Image) (new : Db) (e : Entry) (g : Nat) : Prop where
  writes : Writes c e.next d.db new
  bound : target c new e.next = Log.target e
  digest_eq : e.calculated = digest hash e
  accepted : Log.evaluate d.marker e (Log.observe e d.rows) g = 1

def durable (d : Image) (new : Db) (e : Entry) : Image := ⟨new,e::d.rows,(e.seq,e.stamp)⟩

theorem commit {c hash d new e g} (good : Consistent c hash d) (p : Proposed c hash d new e g) :
    Ready c hash (durable d new e) := by
  obtain ⟨well,grow⟩ := batch p.writes good.well
  have step : decision d.rows e g = 1 := by rw [Log.decision_eq,good.tail]; exact p.accepted
  obtain ⟨_,frame,eligible,_⟩ := Log.accepted p.accepted
  have nz := (Log.snapshot eligible).2.1
  refine ⟨⟨well,?_,?_,(Log.append good.replay step).1,?_,rfl⟩,?_⟩
  · exact List.forall_mem_cons.mpr ⟨p.bound,bound_after good.bound good.replay grow⟩
  · exact List.forall_mem_cons.mpr ⟨p.digest_eq,good.digests⟩
  · intro i snap
    change published i (e::d.rows) ≠ 0
    by_cases hit : i = e.next
    · simp [published,hit,nz]
    · simpa [published,hit] using good.known i (previous p.writes hit snap)
  · change e.seq ≠ 0
    rw [(Log.sealed frame).1]
    exact Nat.succ_ne_zero _

theorem head_seen {name rs} (nz : latest name rs ≠ 0) : published (latest name rs) rs ≠ 0 := by
  refine Log.found.mpr ⟨nz,?_⟩
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    rw [latest] at nz ⊢
    split
    · exact ⟨r,.head _,rfl⟩
    · next no =>
      rw [if_neg no] at nz
      obtain ⟨e,mem,hit⟩ := ih nz
      exact ⟨e,.tail _ mem,hit⟩

inductive Introduction (c : Codec) (db : Db) (i : Nat) : List Entry → Prop where
  | introduced {e past} : e.next = i → target c db i = Log.target e →
      (e.first ≠ 0 → published e.first past ≠ 0) →
      (e.second ≠ 0 → published e.second past ≠ 0) →
      published i past = 0 → Introduction c db i (e::past)
  | older {e past} : Introduction c db i past → Introduction c db i (e::past)

theorem introduce {c db i rs} (bound : Log.Bound (target c db) rs)
    (ok : audit rs = true) (seen : published i rs ≠ 0) : Introduction c db i rs := by
  induction rs with
  | nil => contradiction
  | cons e rs ih =>
    obtain ⟨step,old⟩ := Log.split_row ok
    by_cases earlier : published i rs ≠ 0
    · exact .older (ih (fun r h => bound r (.tail _ h)) old earlier)
    have fresh := Classical.byContradiction earlier
    have same : i = e.next := by
      apply Classical.byContradiction
      intro diff
      simp [published,diff,fresh] at seen
    subst i
    obtain ⟨current,_,eligible,_⟩ := Log.accepted step
    by_cases first : e.seq = 1
    · have genesis := Log.genesis eligible first
      exact .introduced rfl (bound e (.head _)) (by simp [genesis.2.2.1])
        (by simp [genesis.2.2.2.1]) fresh
    have existsRef : e.expected ≠ 0 := by
      intro absent
      have hit : published e.next rs = e.next := Log.branch eligible first absent
      exact (Log.snapshot eligible).2.1 (hit.symm.trans fresh)
    obtain ⟨parent,other⟩ := Log.update eligible existsRef
    refine .introduced rfl (bound e (.head _)) ?_ ?_ fresh
    · have eq : latest e.name rs = e.first := current.trans parent.symm
      rw [← eq]
      exact fun nz => head_seen nz
    · exact fun nz zero => nz (other.trans zero)

theorem parents {c hash d i} (ok : Ready c hash d) (snap : kind c (d.db i) = 3) :
    Introduction c d.db i d.rows := introduce ok.1.bound ok.1.replay (ok.1.known i snap)

end Tig.Numbered.Disk
