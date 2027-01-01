import Installations

namespace Tig.Numbered.Storage

-- Only object paths are covered by Extends. The journal and lock file
-- have their own rules and must not be pinned as immutable bodies.
def objects (f : Probe.Files) : Probe.Files :=
  fun s => if hexWord 64 s then f s else none

private theorem filtered {f batch} {xs : Batch} (fresh : Fresh f batch) (sub : xs ⊆ batch) :
    Fresh (objects f) batch ∧ objects (overlay f xs) = overlay (objects f) xs := by
  refine ⟨⟨fun p mem => by simp [objects,fresh.free _ mem],fresh.digest,fresh.unique⟩,?_⟩
  funext s
  by_cases good : hexWord 64 s = true
  · simp [objects,overlay,good]
  · have miss : xs.lookup s = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p mem
      have valid := address_valid p.2
      rw [fresh.digest _ (sub mem)] at valid
      have ne : s ≠ p.1 := fun eq => good (eq.symm ▸ valid)
      simp [ne]
    simp [objects,overlay,good,miss]

abbrev Tables := (Nat → Nat) × (Nat → Nat)

-- A crash can discard an unsynced rename. The mask supplies one bit
-- per address, never the object's body.
def survive (d l : Nat → Nat) (mask : Nat → Bool) (i : Nat) :=
  if d i != 0 then d i else if mask i then l i else 0

theorem retained (d l : Nat → Nat) (mask : Nat → Bool) (i : Nat) (used : d i ≠ 0) :
    survive d l mask i = d i := by simp [survive,used]

theorem restarted {a : Dictionary} {durable live disk d l}
    (old : Tracks a (objects durable) d) (now : Tracks a (objects live) l)
    (floor : Extends durable disk) (ceiling : Extends disk live) :
    Tracks a (objects disk) (survive d l (fun i => (a.fetch disk i).isSome)) := by
  intro s mem
  rw [survive,old _ mem,now _ mem]
  by_cases valid : hexWord 64 s = true
  · have slot : a.fetch disk (a.code s) = disk s := by
      simp [Dictionary.fetch,mem.assigned.2.1,decoded_utf8]
    simp only [objects,valid,if_true,slot]
    cases before : durable s with
    | some raw => simp [floor s raw valid before,prior,Nat.ne_of_gt (positive raw)]
    | none =>
      cases after : disk s with
      | none => rfl
      | some raw => simp [ceiling s raw valid after,prior]
  · simp [objects,valid,prior]

inductive Change where
  | publish (batch kept : Batch) (sync : Bool)
  | crash (disk : Probe.Files)

def advance (a : Dictionary) (db : Tables) : Change → Tables
  | .publish _ kept sync =>
    let next := kept.foldl (put a) db.2
    (if sync then next else db.1, next)
  | .crash disk =>
    let next := survive db.1 db.2 (fun i => (a.fetch disk i).isSome)
    (next,next)

-- Once a directory sync has established the same occupied slot on
-- both sides, no later cut or mask can alter it, even in a bad batch.
theorem permanent (a : Dictionary) (xs : List Change) {db : Tables} {i value}
    (old : db.1 i = value) (now : db.2 i = value) (nz : value ≠ 0) :
    let endDB := xs.foldl (advance a) db
    endDB.1 i = value ∧ endDB.2 i = value := by
  induction xs generalizing db with
  | nil => exact ⟨old,now⟩
  | cons change xs ih =>
    rw [List.foldl_cons]
    apply ih
    all_goals
      cases change with
      | publish _ kept sync =>
        have same := occupied a kept db.2 i (by rw [now]; exact nz)
        cases sync <;> simp [advance,same,old,now]
      | crash disk =>
        exact (retained db.1 db.2 (fun n => (a.fetch disk n).isSome) i
          (by rw [old]; exact nz)).trans old

-- Record only the object part of FileSessions. Keep the whole proposed
-- batch for numbering even when none of the new files survive.
inductive Changes (f : Probe.Files) : List Change → Probe.Files → Probe.Files → Prop where
  | start : Changes f [] f f
  | cut {xs durable live batch kept} (sync : Bool) :
      Changes f xs durable live → Fresh live batch → kept ⊆ batch →
      (sync = true → kept = batch) →
      Changes f (xs ++ [.publish batch kept sync])
        (if sync then overlay live kept else durable) (overlay live kept)
  | crash {xs durable live disk} :
      Changes f xs durable live → Extends durable disk → Extends disk live →
      Changes f (xs ++ [.crash disk]) disk disk

theorem recorded {admit base f i durable live}
    (sessions : FileSessions admit base f i durable live) :
    ∃ xs, Changes f xs durable live := by
  induction sessions with
  | start => exact ⟨[],.start⟩
  | cut _ _ fresh _ _ sub sync ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.cut _ h fresh sub sync⟩
  | crash _ _ saved ceiling ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.crash h saved ceiling⟩

theorem Changes.exact {f xs durable live} (history : Changes f xs durable live)
    {a : Dictionary} (seed : a.Seeded) {db} (initial : Tracks a (objects f) db) :
    let endDB := xs.foldl (advance a) (db,db)
    Tracks a (objects durable) endDB.1 ∧ Tracks a (objects live) endDB.2 := by
  induction history with
  | start => exact ⟨initial,initial⟩
  | cut sync _ fresh sub _ ih =>
    obtain ⟨ok,eq⟩ := filtered fresh sub
    have next := projected seed ih.2 ok sub
    rw [← eq] at next
    cases sync <;> simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,advance,
      Bool.false_eq_true,if_false,if_true]
    · exact ⟨ih.1,next⟩
    · exact ⟨next,next⟩
  | crash _ saved ceiling ih =>
    have next := restarted ih.1 ih.2 saved ceiling
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,advance]
    exact ⟨next,next⟩

def Names (a : Dictionary) : Change → Prop
  | .publish batch _ _ => ∀ p ∈ batch, a.Named p.1
  | .crash _ => True

theorem Changes.covered {f xs durable live} (history : Changes f xs durable live)
    (a : Dictionary) (seed : a.Seeded) :
    ∃ b, a.Keeps b ∧ ∀ c ∈ xs, Names b c := by
  induction history with
  | start => exact ⟨a,fun _ _ h => h,by simp⟩
  | cut _ _ fresh _ _ ih =>
    obtain ⟨b,ab,prior⟩ := ih
    obtain ⟨bc,last⟩ := numbered (seed.grow ab) fresh
    refine ⟨_,ab.trans bc,fun change mem => ?_⟩
    rcases List.mem_append.mp mem with old | new
    · have h := prior change old
      cases change with
      | publish => exact fun p m => (h p m).keep bc
      | crash => trivial
    · obtain rfl := List.mem_singleton.mp new
      exact last
  | crash _ _ _ ih =>
    obtain ⟨b,ab,prior⟩ := ih
    refine ⟨b,ab,fun change mem => ?_⟩
    rcases List.mem_append.mp mem with old | new
    · exact prior change old
    · obtain rfl := List.mem_singleton.mp new
      trivial

end Tig.Numbered.Storage
