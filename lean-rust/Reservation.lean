import Durability
import ReadTrace
import Merge

namespace Tig

structure Fresh (files : Probe.Files) (batch : Batch) : Prop where
  free : ∀ p ∈ batch, files p.1 = none
  digest : ∀ p ∈ batch, address p.2 = p.1
  unique : (batch.map Prod.fst).Nodup

theorem Fresh.empty (f : Probe.Files) : Fresh f [] := by constructor <;> simp

theorem Fresh.separate {f batch} (good : Fresh f batch) : Separate batch := by
  intro p mem same
  have size := address_length p.2
  rw [good.digest _ mem,same] at size
  contradiction

theorem Fresh.add {f batch key data} (good : Fresh f batch)
    (openSlot : f key = none) (unused : batch.lookup key = none) (id : key = address data) :
    Fresh f ((key,data)::batch) := by
  constructor
  · intro p h
    rcases List.mem_cons.mp h with rfl | old
    · exact openSlot
    · exact good.free _ old
  · intro p h
    rcases List.mem_cons.mp h with rfl | old
    · exact id.symm
    · exact good.digest _ old
  · simp [good.unique]
    intro a inside
    have := List.lookup_eq_none_iff.mp unused (key,a) inside
    simp at this

theorem reserved {files key data before after} (good : Fresh files before)
    (ok : Probe.inspect files (stage before data) = .ok (key,after)) :
    key = address data ∧ Fresh files after ∧ before ⊆ after ∧
      Backed files after key data := by
  unfold stage at ok
  obtain ⟨prior,read,tail⟩ := Probe.sequence ok
  obtain ⟨batch,stored,result⟩ := Probe.sequence tail
  rw [Probe.inspect_lift] at stored
  simp at result
  obtain ⟨rfl,rfl⟩ := result
  unfold probeFile at read
  split at read
  · contradiction
  · next valid =>
    simp at valid
    refine ⟨rfl,?_⟩
    cases prior with
    | none =>
      rw [absent_insert] at stored
      cases stored
      cases eq : before.lookup (address data) with
      | some => rw [eq] at read; cases read
      | none =>
        rw [eq,Probe.inspect_get] at read
        exact ⟨good.add (Except.ok.inj read) eq rfl, List.subset_cons_of_subset _ (by simp),
               valid,rfl,.inl (by simp)⟩
    | some old =>
      obtain ⟨rfl,rfl,_⟩ := occupied_immutable stored
      refine ⟨good,by simp,valid,rfl,?_⟩
      cases eq : before.lookup (address old) with
      | some => rw [eq] at read; cases read; exact .inl rfl
      | none =>
        rw [eq,Probe.inspect_get] at read
        exact .inr ⟨rfl,Except.ok.inj read⟩

theorem patch_fresh {f batch patch changes after} (good : Fresh f batch)
    (ok : Probe.inspect f (stagePatch batch patch) = .ok (changes,after)) :
    Fresh f after ∧ batch ⊆ after ∧ changes.map Prod.fst = patch.map Prod.fst := by
  induction patch generalizing batch changes with
  | nil => cases ok; exact ⟨good,by simp,rfl⟩
  | cons p tail ih =>
    rcases p with ⟨path,_ | data⟩
    · rw [stagePatch] at ok
      obtain ⟨⟨edits,final⟩,more,done⟩ := Probe.sequence ok
      cases done
      obtain ⟨fresh,kept,keys⟩ := ih good more
      exact ⟨fresh,kept,by simp [keys]⟩
    · rw [stagePatch] at ok
      obtain ⟨⟨key,b⟩,first,rest⟩ := Probe.sequence ok
      obtain ⟨⟨edits,final⟩,more,done⟩ := Probe.sequence rest
      cases done
      obtain ⟨_,new,kept,_⟩ := reserved good first
      obtain ⟨fresh,carried,keys⟩ := ih new more
      exact ⟨fresh,List.Subset.trans kept carried,by simp [keys]⟩

-- This projection only tracks immutable files. A crash may keep any
-- subset of unsynced object renames, including unrelated orphans.
def overlay (files : Probe.Files) (batch : Batch) (key : String) : Option Bytes :=
  (batch.lookup key).or (files key)

theorem keep_old {f batch key data} (good : Fresh f batch) (old : f key = some data)
    {survivors : Batch} (cut : survivors ⊆ batch) :
    overlay f survivors key = some data := by
  have absent : survivors.lookup key = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p mem
    have none := good.free p (cut mem)
    by_cases same : key = p.1
    · rw [← same,old] at none; contradiction
    · simp [same]
  simp [overlay,absent,old]

theorem filled {f} {state final : Entries × Batch} {part} (good : Fresh f state.2)
    (ok : Probe.inspect f (saveBucket state part) = .ok final) : Fresh f final.2 := by
  rcases state with ⟨tree,batch⟩
  rcases part with ⟨slot,items⟩
  simp only [saveBucket] at ok
  split at ok
  · cases ok; exact good
  · obtain ⟨_,_,tail⟩ := Probe.sequence ok
    obtain ⟨_,_,tail⟩ := Probe.sequence tail
    obtain ⟨⟨id,b⟩,stored,done⟩ := Probe.sequence tail
    cases done
    exact (reserved good stored).2.1

theorem batch_fresh {f} {state final : Entries × Batch} {parts} (good : Fresh f state.2)
    (ok : Probe.inspect f (List.foldlM saveBucket state parts) = .ok final) :
    Fresh f final.2 := by
  induction parts generalizing state with
  | nil => cases ok; exact good
  | cons p tail ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,h,rest⟩ := Probe.sequence ok
    exact ih (filled good h) rest

theorem prepare_fresh {f batch v row guardID p} (good : Fresh f batch)
    (ok : Probe.inspect f (prepare v batch row guardID) = .ok p) :
    Fresh f p.batch ∧ p.prior = v ∧ p.row = row ∧ p.guardID = guardID := by
  unfold prepare at ok
  split at ok
  · contradiction
  · obtain ⟨_,_,rest⟩ := Probe.sequence ok
    obtain ⟨_,_,rest⟩ := Probe.sequence rest
    split at rest <;> cases rest
    exact ⟨good,rfl,rfl,rfl⟩

theorem edit_fresh {f v name expected incoming g batch changes p}
    (good : Fresh f batch)
    (ok : Probe.inspect f (View.edit v name expected incoming g batch changes) = .ok p) :
    Fresh f p.batch ∧ p.prior = v ∧ p.row.name = name ∧ p.row.expected = expected ∧
    p.guardID = g := by
  unfold View.edit at ok
  obtain ⟨_,_,h⟩ := Probe.sequence ok
  obtain ⟨_,_,h⟩ := Probe.sequence h
  obtain ⟨_,_,h⟩ := Probe.sequence h
  obtain ⟨⟨tree,b⟩,fold,h⟩ := Probe.sequence h
  obtain ⟨_,_,h⟩ := Probe.sequence h
  obtain ⟨⟨_,result⟩,stored,h⟩ := Probe.sequence h
  dsimp only at h
  split at h
  · contradiction
  · obtain ⟨fresh,same,row,guard⟩ :=
      prepare_fresh (reserved (batch_fresh good fold) stored).2.1 h
    exact ⟨fresh,same,by rw [row],by rw [row],guard⟩

theorem init_fresh {f p} (ok : Probe.inspect f init = .ok p) : Fresh f p.batch := by
  obtain ⟨⟨_,_⟩,s,h⟩ := Probe.sequence ok
  exact (prepare_fresh (reserved (.empty f) s).2.1 h).1

theorem fork_shared {f v name id p} (ok : Probe.inspect f (fork v name id) = .ok p) :
    p.batch = [] := by
  unfold fork prepare at ok
  split at ok
  · contradiction
  · obtain ⟨_,_,rest⟩ := Probe.sequence ok
    obtain ⟨_,_,rest⟩ := Probe.sequence rest
    split at rest <;> cases rest
    rfl

theorem change_fresh {f v name expected parse p}
    (ok : Probe.inspect f (View.patch v name expected parse) = .ok p) : Fresh f p.batch := by
  unfold View.patch at ok
  obtain ⟨_,_,h⟩ := Probe.sequence ok
  obtain ⟨_,_,h⟩ := Probe.sequence h
  obtain ⟨⟨_,_⟩,stored,h⟩ := Probe.sequence h
  exact (edit_fresh (patch_fresh (.empty _) stored).1 h).1

theorem merge_fresh {f v name expected incoming g p}
    (ok : Probe.inspect f (View.mergeInto v name expected incoming g) = .ok p) :
    Fresh f p.batch ∧ p.guardID = g := by
  unfold View.mergeInto at ok
  obtain ⟨_,_,h⟩ := Probe.sequence ok
  split at h
  · contradiction
  · obtain ⟨_,_,h⟩ := Probe.sequence h
    obtain ⟨_,_,h⟩ := Probe.sequence h
    obtain ⟨_,_,h⟩ := Probe.sequence h
    obtain ⟨_,_,h⟩ := Probe.sequence h
    obtain ⟨_,_,h⟩ := Probe.sequence h
    obtain ⟨_,_,h⟩ := Probe.sequence h
    obtain ⟨fresh,_,_,_,guard⟩ := edit_fresh (.empty _) h
    exact ⟨fresh,guard⟩

end Tig
