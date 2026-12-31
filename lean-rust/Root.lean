import Program
import Diagnostic

namespace Tig

-- Raw process arguments, including argv[0]. A host supplies one word
-- per index, then the end marker. The trace can end at an invalid word.
def Argv (given : List Bytes) (t : Trace) : Prop :=
  ∀ i r, (⟨Op.arg,i,[]⟩,r) ∈ t →
    match given[i.toNat]? with
    | none => r.errno = 2
    | some bytes => r.errno = 0 ∧ r.bytes = bytes

def wordsOf (done : List String) : List Bytes → Option (List String)
  | [] => some done
  | b::bs => (string? b).bind fun s => wordsOf (done ++ [s]) bs

def Invoked (given : List Bytes) (t : Trace) (status : UInt32) :=
  match wordsOf [] given with
  | none => status = 2 ∧ ∀ p ∈ t, p.1.op = Op.arg
  | some words => ∃ args body, t = args ++ body ∧ Startup 0 [] (2^32) args words.tail ∧
      Outcome words.tail body status ∧
      (words.tail = ["check-codec"] → status = 0 ∧ body = []) ∧
      ∀ path (c : Command), route words.tail = some (path,c.words) →
        (∃ ops out answer, body = ops ++ out ∧ Execution c path ops answer ∧
          Delivered answer out status) ∧
        ∀ u, u <+: body → CommandCut c path u

private theorem actualWords {given t code i acc n} (prior rest : List Bytes)
    (all : given = prior ++ rest) (index : UInt32.toNat i = prior.length)
    (fit : given.length < 2^32) (fuel : rest.length < n)
    (argv : Argv given t) (run : Script.Runs (arguments i acc n) t code) :
    match wordsOf acc.reverse rest with
    | none => code = 2 ∧ ∀ p ∈ t, p.1.op = Op.arg
    | some words => ∃ args body, t = args ++ body ∧ Startup i acc n args words.tail ∧
        Script.Runs (choose words.tail) body code := by
  induction rest generalizing prior i acc n t with
  | nil =>
    cases n with
    | zero => omega
    | succ n =>
      rw [arguments] at run
      cases run with
      | @ask _ _ r tail _ h =>
        have endArgs := argv i r (by simp)
        simp [all,index] at endArgs
        simp only [endArgs,beq_self_eq_true,↓reduceIte] at h
        exact ⟨_,_,rfl,.stop endArgs,h⟩
  | cons b bs ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [arguments] at run
      cases run with
      | @ask _ _ r tail _ h =>
        have head := argv i r (by simp)
        simp [all,index] at head
        dsimp only at h
        rw [head.1,head.2] at h
        simp only [show ((0 : UInt32) == 2) = false by decide, bne_self_eq_false,
          Bool.false_eq_true,↓reduceIte] at h
        rw [wordsOf]
        cases decode : string? b with
        | none =>
          simp only [decode] at h
          cases h
          simp
        | some s =>
          simp only [decode] at h
          have next : (i+1).toNat = (prior ++ [b]).length := by
            rw [all,List.length_append,List.length_cons] at fit
            rw [UInt32.toNat_add,index,List.length_append,List.length_singleton]
            change (prior.length + 1) % 2^32 = _
            exact Nat.mod_eq_of_lt (by omega)
          have more : Argv given tail := fun j y mem => argv j y (List.mem_cons_of_mem _ mem)
          have later := ih (prior ++ [b]) (by simp [all]) next (by simpa using fuel) more h
          simp only [List.reverse_cons] at later
          simp only [Option.bind_some]
          split at later
          · exact ⟨later.1,List.forall_mem_cons.mpr ⟨rfl,later.2⟩⟩
          · obtain ⟨args,body,rfl,start,cmd⟩ := later
            exact ⟨_::args,body,rfl,.arg head.1 (by rwa [head.2]) start,cmd⟩

theorem argv_outcome {given t code} (fit : List.length given < 2^32)
    (argv : Argv given t) (run : Script.Runs program t code) : Invoked given t code := by
  have full := actualWords (i := 0) (acc := []) [] given rfl rfl fit fit argv run
  unfold Invoked
  simp only [List.reverse_nil] at full
  split at full
  · exact full
  · obtain ⟨args,body,rfl,start,cmd⟩ := full
    exact ⟨args,body,rfl,start,outcome cmd,fun eq => cli_codec (eq ▸ cmd),
      fun _ _ route => ⟨Command.finished route cmd,fun _ pre => Command.interrupted route (cmd.front pre)⟩⟩

-- Pin the executable entry point, including its selected result. The
-- subtype returned by execute carries a witness, erased at runtime.
theorem main_wiring : main = (do
    let result ← Script.execute program
    pure result.val) := rfl

def Exited (t : Trace) (code : UInt32) : Prop :=
  Invocation 0 [] (2^32) t code ∧ ExitCode code ∧
  (code = 3 → NoInstall t) ∧
  (∀ p ∈ t, Script.Realized p.1 p.2) ∧
  ∀ given : List Bytes, given.length < 2^32 → Argv given t → Invoked given t code

-- The equality on IO is about Lean's source semantics. It does not
-- attest to the history of a particular kernel or the C calling ABI.
theorem main_checked {before after code}
    (returned : main before = EStateM.Result.ok code after) :
    ∃ t, Script.Runs program t code ∧ Exited t code ∧
      ∀ u, u <+: t → Script.Partial program u := by
  rw [main_wiring] at returned
  change EStateM.bind (Script.execute program) (fun r => EStateM.pure r.val) before =
    EStateM.Result.ok code after at returned
  unfold EStateM.bind EStateM.pure at returned
  split at returned
  · next r _ _ =>
    cases returned
    obtain ⟨t,run,io⟩ := r.property
    obtain ⟨inv,safe⟩ := entry run
    exact ⟨t,run,⟨inv,program_codes run,safe,io,fun _ fit args => argv_outcome fit args run⟩,
      fun _ pre => run.front pre⟩
  · contradiction

end Tig
