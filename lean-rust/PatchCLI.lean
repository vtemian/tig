import FirstRead

namespace Tig

inductive EditCommand where
  | put (path : String)
  | rm (path : String)
  | snapshot

namespace EditCommand

def parse (cmd : EditCommand) (input : Bytes) : Result Patch :=
  match cmd with
  | .put path => .ok [(path,some input)]
  | .rm path => .ok [(path,none)]
  | .snapshot => parsePatch input

def plan (cmd : EditCommand) (name expected : String) (input : Bytes) : Probe Plan := do
  let v ← openView
  return .publish (← v.patch name expected (fun _ => cmd.parse input))

def stdin (cmd : EditCommand) (dir name expected : String) : Script (Result Bytes) := do
  let read ← Script.call .read 0
  if read.errno != 0 then return .error "input error"
  repository dir false (fun _ => cmd.plan name expected read.bytes)

theorem dispatch_put (dir name expected path) :
    dispatch dir ["put",name,expected,path] = stdin (.put path) dir name expected := rfl

theorem dispatch_rm (dir name expected path) :
    dispatch dir ["rm",name,expected,path] =
      repository dir false (fun _ => plan (.rm path) name expected []) := rfl

theorem dispatch_snapshot (dir name expected) :
    dispatch dir ["snapshot",name,expected] = stdin .snapshot dir name expected := rfl

theorem distinct {cmd input edits} (ok : parse cmd input = .ok edits) :
    (edits.map Prod.fst).Nodup := by
  cases cmd with
  | put | rm => cases ok; simp
  | snapshot => exact (patch_sorted ok).2

-- The successful writer plan itself witnesses parsing and distinct keys.
-- An empty patch has no touched paths. The actual input JSON decoder sets
-- the meaning of nonempty snapshot patches, including decoded escapes.
theorem readback {cmd name expected input f writer before p}
    (names : Probe.Names f)
    (planRun : Script.Runs (Probe.run writer (plan cmd name expected input)) before (.ok (.publish p)))
    (reads : Probe.Reads writer f before)
    (healthy : ∀ v, Probe.inspect f openView = .ok v → ClosedLog f v.log)
    (inj : Function.Injective utf8) (fits : ShortStrings) (limit : BoundedObjects (overlay f p.batch))
    {t reply start i d l g}
    (ack : Script.Runs (finish writer (.ok (.publish p))) t (.ok reply))
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) (freshNames : Probe.Names g) :
    reply = idLine p.row.next ∧ ∃ edits, parse cmd input = .ok edits ∧
      ∀ path data, (path,data) ∈ edits → ∀ fd trace result,
        Script.Runs (Probe.run fd (catPlan p.row.next path)) trace result →
        Probe.Reads fd g trace → result = catReply data := by
  have computed := Probe.reads_refine _ names planRun reads
  obtain ⟨v,opened,rest⟩ := Probe.sequence computed
  obtain ⟨candidate,planned,out⟩ := Probe.sequence rest
  cases out
  have parsed : ∃ edits, parse cmd input = .ok edits := by
    obtain ⟨_,_,h⟩ := Probe.sequence planned
    obtain ⟨edits,read,_⟩ := Probe.sequence h
    exact ⟨edits,(Probe.inspect_lift _ _).symm.trans read⟩
  obtain ⟨edits,ok⟩ := parsed
  refine ⟨(receipt_trace ack).1,edits,ok,?_⟩
  intro path data mem fd trace result run io
  exact (patch_after_restart opened (healthy v opened) planned ok (distinct ok) mem
    inj fits limit ack later survives saved file freshNames run io).2

end EditCommand
end Tig
