import Links
import ReadTrace

namespace Tig.Probe

-- Observe the exact key, descriptor, replies and error precedence on a
-- single lookup. No assumption of stable reads or a working disk.
inductive Probed (dir : UInt32) (batch : Batch) (key : String) :
    Trace → Result (Option Bytes) → Prop where
  | invalid : hexWord 64 key = false → Probed dir batch key [] (.error "invalid object ID")
  | cached {raw} : hexWord 64 key = true → batch.lookup key = some raw →
      Probed dir batch key [] (.ok (some raw))
  | missing (f : Reply) : hexWord 64 key = true → batch.lookup key = none → f.errno = 2 →
      Probed dir batch key [(⟨.file,dir,utf8 key⟩,f)] (.ok none)
  | denied (f : Reply) : hexWord 64 key = true → batch.lookup key = none →
      f.errno ≠ 2 → f.errno ≠ 0 →
      Probed dir batch key [(⟨.file,dir,utf8 key⟩,f)] (.error "missing object")
  | opened (f r cl : Reply) : hexWord 64 key = true → batch.lookup key = none → f.errno = 0 →
      Probed dir batch key
        [(⟨.file,dir,utf8 key⟩,f),(⟨.read,f.value,[]⟩,r),(⟨.close,f.value,[]⟩,cl)]
        (if r.errno ≠ 0 ∨ cl.errno ≠ 0 then .error "missing object" else .ok (some r.bytes))

private theorem object_missing {key} (valid : hexWord 64 key = true) :
    missing key = "missing object" := by
  have ne : key ≠ "journal" := by rintro rfl; contradiction
  simp [missing,ne]

private theorem lifted {α dir t} {x y : Result α}
    (h : Script.Runs (run dir (lift x)) t y) : t = [] ∧ y = x := by
  cases x <;> cases h <;> exact ⟨rfl,rfl⟩

private theorem observe {α dir batch key t out} (k : Option Bytes → Result α)
    (h : Script.Runs (run dir (probeFile batch key >>= fun seen => lift (k seen))) t out) :
    ∃ seen, Probed dir batch key t seen ∧ out = (seen >>= k) := by
  unfold probeFile at h
  by_cases valid : hexWord 64 key = true
  · simp only [valid,Bool.not_true,Bool.false_eq_true,if_false] at h
    cases cache : batch.lookup key with
    | some raw =>
      rw [cache] at h
      obtain ⟨rfl,rfl⟩ := lifted (x := k (some raw)) h
      exact ⟨_,.cached valid cache,rfl⟩
    | none =>
      rw [cache] at h
      simp only [get,Bind.bind,thenDo,run,Script.call,Script.thenDo,Pure.pure,
        Function.comp_apply,object_missing valid] at h
      cases h with
      | @ask _ _ f _ _ h =>
        by_cases absent : f.errno = 2
        · simp only [absent,beq_self_eq_true,if_true] at h
          obtain ⟨rfl,rfl⟩ := lifted (x := k none) h
          exact ⟨_,.missing f valid cache absent,rfl⟩
        · by_cases opened : f.errno = 0
          · simp [opened] at h
            cases h with
            | @ask _ _ r _ _ h =>
              cases h with
              | @ask _ _ cl _ _ h =>
                by_cases bad : r.errno ≠ 0 ∨ cl.errno ≠ 0
                · simp only [bad,if_true] at h
                  cases h
                  exact ⟨_,.opened f r cl valid cache opened,by rw [if_pos bad]; rfl⟩
                · simp only [if_neg bad] at h
                  obtain ⟨rfl,rfl⟩ := lifted (x := k (some r.bytes)) h
                  exact ⟨_,.opened f r cl valid cache opened,by rw [if_neg bad]; rfl⟩
          · simp [absent,opened] at h
            cases h
            exact ⟨_,.denied f valid cache absent opened,rfl⟩
  · simp [valid] at h
    cases h
    exact ⟨_,.invalid (Bool.eq_false_iff.mpr valid),rfl⟩

attribute [local instance] probeLaws

-- Prefetch deliberately defers digest verification until after all
-- required inputs have been fetched and the paths have been validated.
def Fetched (dir : UInt32) (batch : Batch) (key : String) (t : Trace) : Result Bytes → Prop
  | .ok raw => Probed dir batch key t (.ok (some raw))
  | .error e => Probed dir batch key t (.error e) ∨
      (Probed dir batch key t (.ok none) ∧ e = "missing object")

theorem fetched {dir batch key t out} (h : Script.Runs (run dir (fetch batch key)) t out) :
    Fetched dir batch key t out := by
  let k : Option Bytes → Result Bytes := fun
    | none => .error "missing object"
    | some raw => .ok raw
  have eq : fetch batch key = (probeFile batch key >>= fun seen => lift (k seen)) := by
    unfold fetch
    congr 1
    funext seen
    cases seen <;> rfl
  rw [eq] at h
  obtain ⟨seen,got,rfl⟩ := observe k h
  cases seen with
  | error => exact Or.inl got
  | ok prior =>
    cases prior with
    | none => exact Or.inr ⟨got,rfl⟩
    | some => exact got

def inspected (key : String) : Option Bytes → Result Bytes
  | none => .error "missing object"
  | some raw => verified key raw

theorem read_object {dir batch key t out}
    (h : Script.Runs (run dir (loadObject batch key)) t out) :
    ∃ seen, Probed dir batch key t seen ∧ out = (seen >>= inspected key) := by
  apply observe
  have eq : loadObject batch key = (probeFile batch key >>= fun x => lift (inspected key x)) := by
    unfold loadObject fetch
    rw [bind_assoc]
    congr 1
    funext x
    cases x <;> rfl
  rwa [← eq]

def reservation (batch : Batch) (raw : Bytes) (seen : Option Bytes) :=
  (reserveFile seen raw batch (address raw)).map (fun next => (address raw,next))

theorem reserved {dir batch raw t out}
    (h : Script.Runs (run dir (stage batch raw)) t out) :
    ∃ seen, Probed dir batch (address raw) t seen ∧ out = (seen >>= reservation batch raw) := by
  apply observe
  have eq : stage batch raw =
      (probeFile batch (address raw) >>= fun x => lift (reservation batch raw x)) := by
    unfold stage reservation
    dsimp only
    congr 1
    funext x
    cases reserveFile x raw batch (address raw) <;> rfl
  rwa [← eq]

theorem reuse {raw old batch key} :
    reserveFile (some old) raw batch key =
      if address old ≠ key then .error "object digest mismatch"
      else if old = raw then .ok batch else .error "object collision" := by
  by_cases hash : address old = key <;> by_cases same : old = raw <;>
    simp_all [reserveFile,verified,reserve,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Probed.absent {dir batch key t} (got : Probed dir batch key t (.ok none)) :
    hexWord 64 key = true ∧ batch.lookup key = none ∧
      ∃ f, t = [(⟨.file,dir,utf8 key⟩,f)] ∧ f.errno = 2 := by
  generalize eq : Except.ok none = seen at got
  cases got with
  | missing f valid miss err => exact ⟨valid,miss,f,rfl,err⟩
  | opened => split at eq <;> cases eq
  | _ => cases eq

-- The Linux adapter appends one terminator with CString. None of the
-- bytes selected by the proof of insertion can cut the name short.
theorem leaf {key : String} (good : hexWord 64 key = true) :
    (utf8 key ++ [0]).length = 65 ∧ (0 : UInt8) ∉ utf8 key := by
  let valid := fun c : Char => c.isDigit || ('a' ≤ c && c ≤ 'f')
  have ascii (xs : List Char) (all : xs.all valid = true) :
      (xs.flatMap String.utf8EncodeChar).length = xs.length ∧
      (0 : UInt8) ∉ xs.flatMap String.utf8EncodeChar := by
    induction xs with
    | nil => simp
    | cons c xs ih =>
      obtain ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp all
      change ((c.val ≥ 48 && c.val ≤ 57) || ((97 : UInt32) ≤ c.val && c.val ≤ 102)) = true at ok
      simp [UInt32.le_iff_toNat_le,ge_iff_le] at ok
      have small : c.val.toNat ≤ 127 := by omega
      have nz : UInt8.ofNat c.val.toNat ≠ 0 := by
        intro h
        have := congrArg UInt8.toNat h
        simp at this
        omega
      have distinct : (0 : UInt8) ≠ c.val.toUInt8 := Ne.symm nz
      simp [String.utf8EncodeChar,small,distinct,(ih rest).1,(ih rest).2]
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp good
  have two := ascii key.data all
  change (key.data.flatMap String.utf8EncodeChar ++ [0]).length = 65 ∧ _
  exact ⟨by rw [List.length_append,two.1,show key.data.length = 64 from eq_of_beq len]; decide,two.2⟩

theorem inserted {dir batch raw t key next}
    (h : Script.Runs (run dir (stage batch raw)) t (.ok (key,next))) (changed : next ≠ batch) :
    key = address raw ∧ hexWord 64 key = true ∧ batch.lookup key = none ∧
    next = (key,raw)::batch ∧ ∃ f, t = [(⟨.file,dir,utf8 key⟩,f)] ∧ f.errno = 2 := by
  obtain ⟨seen,got,same⟩ := reserved h
  cases seen with
  | error => contradiction
  | ok prior =>
    change Except.ok (key,next) = reservation batch raw prior at same
    cases prior with
    | some old =>
      unfold reservation at same
      cases occupied : reserveFile (some old) raw batch (address raw) with
      | error => rw [occupied] at same; contradiction
      | ok after =>
        rw [occupied] at same
        cases same
        exact False.elim (changed (occupied_immutable occupied).1.symm)
    | none =>
      cases same
      exact ⟨rfl,got.absent.1,got.absent.2.1,rfl,got.absent.2.2⟩

end Tig.Probe
