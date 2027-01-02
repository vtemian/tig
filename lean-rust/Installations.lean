import Storage
import Renames

namespace Tig.Numbered.Storage

-- Fold the individual numeric installations in the order in which the
-- files are renamed. The calculated key is computed from the actual body.
def put (a : Dictionary) (db : Nat → Nat) (p : String × Bytes) :=
  install db (a.code p.1) (a.code (address p.2)) (body p.2)

theorem occupied (a : Dictionary) (xs : Batch) (db : Nat → Nat) (i : Nat)
    (used : db i ≠ 0) : xs.foldl (put a) db i = db i := by
  induction xs generalizing db with
  | nil => rfl
  | cons p xs ih =>
    have same : put a db p i = db i := preserves db _ _ _ i used
    rw [List.foldl_cons,ih _ (by rw [same]; exact used),same]

-- A cut can retain a subset of a batch. Even a repeated pair in the
-- survivor list is harmless, because its second install reuses the body.
theorem projected {a : Dictionary} {f batch db} {xs : Batch}
    (seed : a.Seeded) (tracks : Tracks a f db) (fresh : Fresh f batch)
    (sub : xs ⊆ batch) :
    Tracks a (overlay f xs) (xs.foldl (put a) db) := by
  intro s named
  have before := tracks s named
  clear tracks
  induction xs generalizing db with
  | nil => exact before
  | cons p xs ih =>
    rw [List.foldl_cons]
    have mem : p ∈ batch := sub (by simp)
    by_cases hit : s = p.1
    · subst s
      rw [fresh.free _ mem] at before
      have empty : db (a.code p.1) = 0 := before
      have step : put a db p (a.code p.1) = body p.2 := by
        unfold put
        apply lookup
        have nz : a.code p.1 ≠ 0 := (a.index seed).positive _
        simp [stage,fresh.digest _ mem,empty,nz,Nat.ne_of_gt (positive p.2)]
      have nonzero : put a db p (a.code p.1) ≠ 0 := by
        rw [step]
        exact Nat.ne_of_gt (positive _)
      rw [occupied _ _ _ _ nonzero,step]
      simp [overlay,prior,List.lookup]
    · have diff : a.code s ≠ a.code p.1 := fun h => hit ((a.index seed).unique h)
      have same : put a db p (a.code s) = prior (f s) := by
        simp [put,install,diff,before]
      simpa [overlay,List.lookup,beq_eq_false_iff_ne.mpr hit] using
        ih (fun _ h => sub (List.mem_cons_of_mem _ h)) same

def enlarge (a : Dictionary) (batch : Batch) :=
  a.extend (batch.map (fun p => utf8 p.1))

theorem numbered {a : Dictionary} {f batch} (seed : a.Seeded) (fresh : Fresh f batch) :
    a.Keeps (enlarge a batch) ∧ ∀ p ∈ batch, (enlarge a batch).Named p.1 := by
  obtain ⟨keep,assigned⟩ := a.extended (batch.map (fun p => utf8 p.1))
  refine ⟨keep,fun p mem => Dictionary.named (seed.grow keep) _ ?_
    (assigned _ (List.mem_map_of_mem mem))⟩
  intro blank
  have size := address_length p.2
  rw [fresh.digest _ mem,blank] at size
  contradiction

-- One dictionary covers the whole proposal before we know which of
-- its renames will complete. An unfinished write has no numeric effect.
theorem stopped {a : Dictionary} {f batch dir tmp pre t last}
    (seed : a.Seeded) (fresh : Fresh f batch)
    (front : pre <+: objectSteps batch) (done : Step.Completed dir tmp pre t last) :
    let b := enlarge a batch
    a.Keeps b ∧ (∀ p ∈ batch, b.Named p.1) ∧
    ∃ kept tail, kept <+: Renames.ordered batch ∧ pre = Renames.replacements kept ++ tail ∧
      tail.length < 6 ∧ ∀ db, Tracks b f db →
        Tracks b (Renames.image f t) (kept.foldl (put b) db) := by
  obtain ⟨kept,tail,part,eq,short,visible,_⟩ := Renames.partial_objects fresh front done
  have perm : (Renames.ordered batch).Perm batch := List.mergeSort_perm _ _
  obtain ⟨keep,names⟩ := numbered seed fresh
  refine ⟨keep,names,kept,tail,part,eq,short,fun db start => ?_⟩
  rw [visible]
  exact projected (seed.grow keep) start fresh (fun _ h => perm.mem_iff.mp (part.subset h))

theorem receipt {a : Dictionary} {p : Proposal} {f dir t reply}
    (seed : a.Seeded) (fresh : Fresh f p.batch)
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply)) :
    let b := enlarge a p.batch
    a.Keeps b ∧ (∀ q ∈ p.batch, b.Named q.1) ∧
    ∃ objects rest fd, t = objects ++ rest ∧
      Step.Completed dir 0 (objectSteps p.batch) objects fd ∧
      ∀ db, Tracks b f db →
        Tracks b (Renames.image f objects) ((Renames.ordered p.batch).foldl (put b) db) := by
  obtain ⟨objects,rest,fd,eq,done,visible,_⟩ := Renames.receipt_objects fresh ack
  obtain ⟨keep,names⟩ := numbered seed fresh
  refine ⟨keep,names,objects,rest,fd,eq,done,fun db start => ?_⟩
  have perm : (Renames.ordered p.batch).Perm p.batch := List.mergeSort_perm _ _
  rw [visible,← Renames.permute perm fresh.unique]
  exact projected (seed.grow keep) start fresh perm.subset

end Tig.Numbered.Storage
