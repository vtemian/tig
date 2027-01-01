import Publish
import History
import JsonOutput
import Stream
import Template
import LogReader

namespace Tig

abbrev BoundRow := Row × Snapshot
def bindEvent (p : BoundRow) := p.1.attach p.2
def events (rs : List BoundRow) : Journal := rs.reverse.map bindEvent

structure View where
  rows : List BoundRow
  checked : replay (events rows) = true
  image : Packed.Image (rows.map Prod.fst)

def View.log (v : View) := events v.rows
theorem View.create_self (v : View) : (⟨v.rows,v.checked,.make _⟩ : View) = v := by
  cases v with
  | mk rows checked image => rw [image.unique]

-- Avoid running the full encoder during process initialization.
def View.blank : View :=
  ⟨[],rfl,⟨pack (magic ++ (frame "" ++ frame "")), "", unpack_pack _, rfl⟩⟩

-- Read each distinct target once, in first-publication order. Semantic
-- replay starts only after the last authenticated target has been loaded.
abbrev Index := List (String × Snapshot)

def attachRows (cache : Index) : List Row → Probe (List BoundRow)
  | [] => .done []
  | r :: rs => do
    let s ← match cache.lookup r.next with
      | some s => pure s
      | none => loadSnapshot [] r.next
    return (r,s) :: (← attachRows ((r.next,s)::cache) rs)

namespace Packed

-- Same probe, including every failure and the order of the checks.
-- No data from a hint is trusted in place of a digest comparison.
def root (hint : Option Template) (key : String) : Probe Snapshot :=
  if !hexWord 64 key then .fail "invalid object ID"
  else .read key fun
    | none => .fail "missing object"
    | some a =>
      if rootAddress a hint = key then .lift (decode a hint)
      else .fail "object digest mismatch"

theorem root_exact (hint : Option Template) (key : String) :
    root hint key = loadSnapshot [] key := by
  unfold root loadSnapshot loadObject fetch probeFile
  split
  · rfl
  · apply congrArg (Probe.read key)
    funext reply
    cases reply with
    | none => rfl
    | some a =>
      by_cases good : address (unpack a) = key <;>
        simp [rootAddress_exact,decode_exact,good,Probe.thenDo,verified,Probe.lift,Pure.pure]

-- Planner reads outside the replay cache must still authenticate the
-- file on each access. Staged snapshots take precedence over disk.
def loadRoot (batch : Batch) (key : String) : Probe Snapshot :=
  if !hexWord 64 key then .fail "invalid object ID"
  else match batch.lookup key with
    | none => root none key
    | some data => do
      let bytes ← Probe.lift (verified key data)
      .lift (decode (pack bytes) none)

@[csimp] theorem compiled_load : loadSnapshot = loadRoot := by
  funext batch key
  unfold loadRoot loadSnapshot loadObject fetch probeFile
  split
  · rfl
  · next valid =>
    cases found : batch.lookup key with
    | none =>
      rw [root_exact]
      unfold loadSnapshot loadObject fetch probeFile
      rw [if_neg valid]
      rfl
    | some data =>
      simp only [decode_exact,unpack_pack]
      rfl

-- Keep one nonempty parent template, independent of history length.
-- Defer construction until another distinct target actually needs it.
private def remember (hint : Option (Thunk (Option Template))) (id : String) (s : Snapshot) :=
  if hint.isSome || s.tree.isEmpty then hint else some (Thunk.mk fun _ => template id s.tree)

def rows (hint : Option (Thunk (Option Template))) (cache : Index) : List Row → Probe (List BoundRow)
  | [] => .done []
  | r :: rs => do
    let s ← match cache.lookup r.next with
      | some s => pure s
      | none => root (hint.bind Thunk.get) r.next
    return (r,s) :: (← rows (remember hint r.next s) ((r.next,s)::cache) rs)

theorem rows_exact (hint : Option (Thunk (Option Template))) (cache : Index) (rs : List Row) :
    rows hint cache rs = attachRows cache rs := by
  induction rs generalizing hint cache with
  | nil => rfl
  | cons r rs ih =>
    rw [rows,attachRows]
    cases hit : cache.lookup r.next <;> simp only [root_exact,ih]

def replayRows := rows none

@[csimp] theorem compiled_rows : attachRows = replayRows :=
  funext fun cache => funext fun rs => (rows_exact none cache rs).symm

end Packed

def openView : Probe View := do
  let some data ← Probe.get "journal" | .fail "missing journal"
  let rs ← Probe.lift (readLog data)
  let bound ← attachRows [] rs
  if h : replay (events bound) = true then return ⟨bound,h,.make _⟩
  else .fail "journal rejected"

namespace Packed

private def reuse {rs} (image : Image rs) (bound : List BoundRow) :
    Image (bound.map Prod.fst) :=
  if same : rs = bound.map Prod.fst then same ▸ image else .make _

def inspectLog : Probe View :=
  .read "journal" fun
    | none => .fail "missing journal"
    | some a => do
      let data ← Probe.lift (logAt a)
      let bound ← attachRows [] data.1
      if h : replay (events bound) = true then return ⟨bound,h,reuse data.2 bound⟩
      else .fail "journal rejected"

@[csimp] theorem compiled_open : openView = inspectLog := by
  unfold openView inspectLog
  apply congrArg (Probe.read "journal")
  funext reply
  cases reply with
  | none => rfl
  | some a =>
    simp only [Function.comp_apply,Option.map,Probe.thenDo,logAt_exact,Image.unique (reuse _ _)]
    cases decode : readLog (unpack a) <;> rfl

end Packed

def View.current (v : View) (name : String) : Probe String :=
  match head name v.log with
  | none => .fail "unknown ref"
  | some tip => pure tip

def View.history (v : View) (name : String) : Probe Bytes := do
  let _ ← v.current name
  return jsonArray ((v.rows.filter (fun x => x.1.name == name)).map (fun x => x.1.next))

def View.expect (v : View) (name id : String) : Probe Unit :=
  if !hexWord 64 id then .fail "invalid expected ID"
  else if head name v.log != some id then .fail "conflict"
  else pure ()

theorem preflight_stale (v : View) (name id : String)
    (ok : hexWord 64 id = true) (staleID : head name v.log ≠ some id) :
    v.expect name id = .fail "conflict" := by simp [View.expect,ok,staleID]

-- There is no constructor for an unchecked publication.
structure Proposal where
  prior : View
  batch : Batch
  row : Row
  target : Snapshot
  guardID : Option String
  allowed : check prior.log (row.attach target) guardID = .accept

def Proposal.bytes (p : Proposal) := encodeLog (p.prior.rows.map Prod.fst ++ [p.row])
def Proposal.event (p : Proposal) := p.row.attach p.target
def Proposal.packed (p : Proposal) :=
  Packed.appendLog p.prior.image.raw p.prior.image.stamp p.row

def Proposal.extended (p : Proposal) := unpack p.packed

@[csimp] theorem Proposal.compiled_bytes : Proposal.bytes = Proposal.extended :=
  funext fun p => (Packed.append_exact p.prior.image p.row).symm

def Proposal.install (p : Proposal) (dir : UInt32) :=
  Step.play dir 0 (Step.program p.batch p.bytes)

def Proposal.playPacked (p : Proposal) (dir : UInt32) :=
  Step.play dir 0 (Step.programRaw p.batch p.packed)

-- Equality of the entire interaction tree, including failed writes,
-- interruptions, and every sync before and after the atomic rename.
@[csimp] theorem Proposal.compiled_install : Proposal.install = Proposal.playPacked := by
  funext p dir
  rw [install,compiled_bytes,extended,Step.packed_program]
  rfl

theorem Proposal.replayable (p : Proposal) :
    replay (events (p.prior.rows ++ [(p.row,p.target)])) = true := by
  simpa [events,View.log,bindEvent] using accepted p.allowed p.prior.checked

theorem Proposal.other (p : Proposal) (name : String) (different : name ≠ p.row.name) :
    head name (p.event :: p.prior.log) = head name p.prior.log := by
  simp [head,Proposal.event,Row.attach,Ne.symm different]

theorem Proposal.guarded (p : Proposal) {id} (g : p.guardID = some id) :
    id = p.row.next := requiredID (g ▸ p.allowed : check p.prior.log p.event (some id) = .accept)

theorem Proposal.retained (p : Proposal) {disk k}
    (later : Runs (restart p.prior.log p.event p.guardID .synced disk) k) :
    p.event ∈ k ∧ ∃ tip, recover k p.row.name = some (some tip) ∧ Chain k p.row.next tip :=
  recoveredReceipt p.prior.checked p.allowed later

theorem Proposal.noABA (p : Proposal) {disk k old retry g}
    (expect : p.event.expected = some old)
    (later : Runs (restart p.prior.log p.event p.guardID .synced disk) k)
    (imm : Immutable k) (same : Event.name retry = p.row.name)
    (staleID : retry.expected = some old) : check k retry g = .conflict :=
  superseded p.prior.checked p.allowed expect later imm same staleID

def prepare (v : View) (batch : Batch) (r : Row) (required : Option String) :
    Probe Proposal := do
  if !validRef r.name then .fail "invalid ref"
  let target ← loadSnapshot batch r.next
  match h : check v.log (r.attach target) required with
  | .accept => pure ⟨v,batch,r,target,required,h⟩
  | .conflict => .fail "conflict"
  | .invalid => .fail "invalid publication"

def init : Probe Proposal := do
  let (key,batch) ← stage [] (snapshot {})
  prepare .blank batch ⟨"main","",key⟩ none

def fork (v : View) (name id : String) := prepare v [] ⟨name,"",id⟩ none

-- An exact prefix in the on-disk framing, not just list membership.
theorem Proposal.preceding (p : Proposal) :
    p.bytes = magic ++ prefixRows "" (p.prior.rows.map Prod.fst) ++
      encodeRows (lastSeal "" (p.prior.rows.map Prod.fst)) [p.row] := by
  simp [Proposal.bytes, encodeLog, log_extension, List.append_assoc]

end Tig
