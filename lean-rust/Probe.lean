import Platform
import Journal

namespace Tig

-- A planner can inspect bytes, never install a file or release the lock.
inductive Probe (α : Type) where
  | done (a : α)
  | fail (reason : String)
  | read (key : String) (next : Option ByteArray → Probe α)

namespace Probe
variable {α β : Type}

def thenDo (p : Probe α) (f : α → Probe β) : Probe β :=
  match p with
  | .done a => f a
  | .fail e => .fail e
  | .read k next => .read k (fun x => thenDo (next x) f)

instance : Monad Probe where
  pure := done
  bind := thenDo

def lift : Result α → Probe α
  | .ok a => done a
  | .error e => fail e

def get (key : String) : Probe (Option Bytes) := .read key (done ∘ Option.map unpack)

def missing (key : String) := if key == "journal" then "missing journal" else "missing object"

def run (dir : UInt32) (p : Probe α) : Script (Result α) :=
  match p with
  | .done x => .done (.ok x)
  | .fail e => .done (.error e)
  | .read key next => do
    let f ← Script.call .file dir (utf8 key)
    if f.errno == 2 then run dir (next none)
    else if f.errno != 0 then return .error (missing key)
    else
      let r ← Script.call .read f.value
      let closed ← Script.call .close f.value
      if r.errno != 0 || closed.errno != 0 then return .error (missing key)
      else run dir (next (some r.raw))

abbrev Files := String → Option Bytes

def inspect (files : Files) (p : Probe α) : Result α :=
  match p with
  | .done x => .ok x
  | .fail e => .error e
  | .read key next => inspect files (next ((files key).map pack))

@[simp] theorem inspect_bind (f : Files) (p : Probe α) (k : α → Probe β) :
    inspect f (p >>= k) = (inspect f p >>= fun a => inspect f (k a)) := by
  induction p with
  | done | fail => rfl
  | read key next ih => exact ih ((f key).map pack)

@[simp] theorem inspect_get (f : Files) (key : String) :
    inspect f (get key) = .ok (f key) := by
  rw [get,inspect]
  cases f key <;> simp [inspect]

@[simp] theorem inspect_pure (f : Files) (a : α) : inspect f (pure a) = .ok a := rfl
@[simp] theorem inspect_fail (f : Files) (e : String) :
    inspect (α := α) f (fail e) = .error e := rfl
@[simp] theorem inspect_lift (f : Files) (x : Result α) :
    inspect f (lift x) = x := by cases x <;> rfl

def ReadOnly (t : Trace) := ∀ qr ∈ t, qr.1.op ∈ [Op.file, Op.read, Op.close]

theorem readonly (dir) (p : Probe α) {t x} (h : Script.Runs (run dir p) t x) :
    ReadOnly t := by
  induction p generalizing t with
  | done | fail => cases h; simp [ReadOnly]
  | read key next ih =>
    rw [run] at h
    simp only [Bind.bind, Script.thenDo, Script.call, Pure.pure] at h
    cases h with
    | ask h =>
      dsimp only at h
      split at h
      · exact fun _ mem => (List.mem_cons.mp mem).elim (by rintro rfl; simp) (ih _ h _)
      · split at h
        · cases h; simp [ReadOnly]
        · cases h with
          | ask h =>
            cases h with
            | ask h =>
              dsimp only at h
              split at h
              · cases h; simp [ReadOnly]
              · have tail := ih _ h
                simp [ReadOnly] at tail ⊢
                exact tail

end Probe

abbrev Batch := List (String × Bytes)

def probeFile (batch : Batch) (key : String) : Probe (Option Bytes) :=
  if !hexWord 64 key then .fail "invalid object ID"
  else match batch.lookup key with
    | some data => .done (some data)
    | none => .get key

def fetch (batch : Batch) (key : String) : Probe Bytes := do
  let some data ← probeFile batch key | .fail "missing object"
  return data

def verified (key : String) (data : Bytes) : Result Bytes :=
  if address data = key then .ok data else .error "object digest mismatch"

def loadObject (batch : Batch) (key : String) : Probe Bytes := do
  .lift (verified key (← fetch batch key))

def loadSnapshot (batch : Batch) (key : String) : Probe Snapshot := do
  .lift (readSnapshot (← loadObject batch key))

def reserveFile (prior : Option Bytes) (data : Bytes) (batch : Batch) (key : String) :
    Result Batch := do
  if let some bytes := prior then
    let _ ← verified key bytes
  match reserve prior.isSome (prior == some data) with
  | .insert => return (key,data) :: batch
  | .reuse => return batch
  | .reject => .error "object collision"

def stage (batch : Batch) (data : Bytes) : Probe (String × Batch) := do
  let key := address data
  let prior ← probeFile batch key
  return (key, ← .lift (reserveFile prior data batch key))

theorem occupied_immutable {before after data key old}
    (h : reserveFile (some old) data before key = .ok after) :
    before = after ∧ old = data ∧ address old = key := by
  by_cases a : address old = key <;> by_cases b : old = data <;>
    simp [reserveFile, verified, reserve, Bind.bind, Except.bind, a, b, pure, Except.pure] at h <;> grind

theorem absent_insert (before data key) :
    reserveFile none data before key = .ok ((key,data) :: before) := rfl

end Tig
