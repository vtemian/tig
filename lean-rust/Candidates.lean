import Storage
import Probed

namespace Tig

-- Invert a successful composition without assuming every repetition
-- of a lookup observed the same file.
theorem Probe.split_run {α β} {p : Probe α} {k : α → Probe β} {dir t b}
    (h : Script.Runs ((p >>= k).run dir) t (.ok b)) :
    ∃ a left right, t = left ++ right ∧ Script.Runs (p.run dir) left (.ok a) ∧
      Script.Runs ((k a).run dir) right (.ok b) := by
  induction p generalizing t with
  | done a => exact ⟨a,[],t,rfl,.done _,h⟩
  | fail => cases h
  | read key after ih =>
    simp only [Probe.run,Bind.bind,Probe.thenDo,Script.thenDo,Script.call,Pure.pure] at h ⊢
    cases h with
    | @ask _ _ f _ _ h =>
      by_cases absent : f.errno = 2
      · simp [absent] at h
        obtain ⟨a,left,right,rfl,head,tail⟩ := ih _ h
        refine ⟨a,_::left,right,rfl,.ask ?_,tail⟩
        simpa [absent] using head
      · by_cases opened : f.errno = 0
        · simp [opened] at h
          cases h with
          | @ask _ _ r _ _ h =>
            cases h with
            | @ask _ _ cl _ _ h =>
              dsimp only at h
              split at h
              · cases h
              · next good =>
                obtain ⟨a,left,right,rfl,head,tail⟩ := ih _ h
                refine ⟨a,_::_::_::left,right,rfl,.ask ?_,tail⟩
                simp [opened]
                exact .ask (.ask (by simpa [good] using head))
        · simp [absent,opened] at h
          cases h

namespace Numbered

-- Retain each staging attempt, including the ones that return the
-- original batch. A sorted list of new files would lose that information.
structure Trial where
  before : Batch
  raw : Bytes
  key : String
  calls : Trace
  after : Batch

namespace Trial

def Ran (dir : UInt32) (x : Trial) :=
  Script.Runs ((Tig.stage x.before x.raw).run dir) x.calls (.ok (x.key,x.after))

def reused (x : Trial) := x.after.length == x.before.length

theorem proposed {dir x} (ok : Ran dir x) :
    x.key = address x.raw ∧
    ((x.reused = true ∧ x.after = x.before ∧
        Probe.Probed dir x.before x.key x.calls (.ok (some x.raw))) ∨
     (x.reused = false ∧ x.after = (x.key,x.raw)::x.before ∧
        Probe.Probed dir x.before x.key x.calls (.ok none))) := by
  rcases x with ⟨before,raw,key,calls,after⟩
  obtain ⟨seen,got,same⟩ := Probe.reserved ok
  cases seen with
  | error => contradiction
  | ok prior =>
    change Except.ok (key,after) = Probe.reservation before raw prior at same
    cases prior with
    | none =>
      cases same
      exact ⟨rfl,.inr ⟨by simp [reused],rfl,got⟩⟩
    | some old =>
      unfold Probe.reservation at same
      cases occupied : reserveFile (some old) raw before (address raw) with
      | error => rw [occupied] at same; contradiction
      | ok batch =>
        rw [occupied] at same
        cases same
        obtain ⟨rfl,rfl,_⟩ := occupied_immutable occupied
        exact ⟨rfl,.inl ⟨by simp [reused],rfl,got⟩⟩

-- The numeric address fields of Proposed. The old token is zero only
-- for a new file. The proposed and calculated keys are not inputs.
def decision (a : Dictionary) (x : Trial) :=
  let key := a.code x.key
  Storage.stage key (a.code (address x.raw)) (if x.reused then key else 0) key

theorem decision_exact {a : Dictionary} {dir x} (seed : a.Seeded) (ok : Ran dir x) :
    decision a x = if x.reused then 1 else 2 := by
  have pos : a.code x.key ≠ 0 := (a.index seed).positive _
  unfold decision
  rw [← (proposed ok).1]
  cases x.reused <;> simp [Storage.stage,pos]

def number (a : Dictionary) (xs : List Trial) :=
  a.extend (xs.map (fun x => utf8 x.key))

theorem tagged {a : Dictionary} {dir} {xs : List Trial} (seed : a.Seeded) (all : ∀ x ∈ xs, Ran dir x) :
    let b := number a xs
    a.Keeps b ∧ ∀ c, b.Keeps c →
      xs.map (fun x => some (b.code x.key)) = xs.map (fun x => c.lookup (utf8 x.key)) ∧
      xs.map (decision c) = xs.map (fun x => if x.reused then 1 else 2) := by
  obtain ⟨kept,assigned⟩ := a.extended (xs.map (fun x : Trial => utf8 x.key))
  refine ⟨kept,fun c more => ⟨?_,?_⟩⟩
  · apply List.map_congr_left
    intro x mem
    have nonempty : x.key ≠ "" := by
      intro blank
      have len := address_length x.raw
      rw [← (proposed (all x mem)).1,blank] at len
      contradiction
    have named := Dictionary.named (seed.grow kept) _ nonempty
      (assigned _ (List.mem_map_of_mem mem))
    exact (more _ _ named.assigned.1).symm
  · exact List.map_congr_left (fun x mem => decision_exact ((seed.grow kept).grow more) (all x mem))

-- Changes list the expected address for each put and preserve deletes.
def expected (xs : Patch) : Tig.Changes :=
  xs.map (fun p => (p.1,p.2.map (fun raw => address (Tig.tagged "blob" raw))))

def blobs (xs : Patch) : List Bytes :=
  xs.filterMap (fun p => p.2.map (Tig.tagged "blob"))

-- This relation enforces continuity of the batch passed between calls.
inductive Series (dir : UInt32) : Batch → List Trial → Batch → Prop where
  | nil (b) : Series dir b [] b
  | cons {x xs last} : Ran dir x → Series dir x.after xs last →
      Series dir x.before (x::xs) last

theorem Series.all {dir before xs after} (stages : Series dir before xs after) :
    ∀ x ∈ xs, Ran dir x := by
  induction stages with
  | nil => simp
  | cons head _ ih => exact List.forall_mem_cons.mpr ⟨head,ih⟩

theorem staged {before edits dir t changes after}
    (run : Script.Runs ((stagePatch before edits).run dir) t (.ok (changes,after))) :
    changes = expected edits ∧ ∃ xs, Series dir before xs after ∧
      xs.map Trial.raw = blobs edits ∧ t = xs.flatMap Trial.calls := by
  induction edits generalizing before changes t with
  | nil => cases run; exact ⟨rfl,[],.nil _,rfl,rfl⟩
  | cons pair edits ih =>
    rcases pair with ⟨path,_ | data⟩
    · rw [stagePatch] at run
      obtain ⟨⟨tail,b⟩,left,right,rfl,rest,done⟩ := Probe.split_run run
      cases done
      obtain ⟨rfl,xs,series,keys,trace⟩ := ih rest
      exact ⟨rfl,xs,series,keys,by simp [trace]⟩
    · rw [stagePatch] at run
      obtain ⟨⟨key,b⟩,first,more,rfl,head,later⟩ := Probe.split_run run
      obtain ⟨⟨tail,last⟩,left,right,rfl,rest,done⟩ := Probe.split_run later
      cases done
      obtain ⟨rfl,xs,series,keys,trace⟩ := ih rest
      let x : Trial := ⟨before,Tig.tagged "blob" data,key,first,b⟩
      have actual : Ran dir x := head
      have id : key = address (Tig.tagged "blob" data) := (proposed actual).1
      refine ⟨by rw [id]; rfl,x::xs,.cons actual series,?_,?_⟩
      · rw [List.map_cons,keys]
        rfl
      · simp [x,trace]

end Trial
end Numbered
end Tig
