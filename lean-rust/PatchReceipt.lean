import EditReceipt

namespace Tig.Tx
open Numbered WireFrame Continuity

variable {dir : UInt32} {load ops tail : Trace} {p : Proposal} {v : View}
  {a : Dictionary} {seed : a.Seeded} {ids : List Nat} {front : Bytes}
  {name id path key : String} {args : List String} {t : Trace} {batch : Batch}
  {xs : List Trial} {edits : Patch} {op : EditCommand}

def Updated (dir : UInt32) (work ops : Trace) (p : Proposal) (edits : Patch) (id : String) :=
  ∀ (image : Trace → Probe.Files) (pre : Trace), Probe.Stable dir (image pre) work →
    Visibility.Honors image dir pre (Renames.ordered p.batch) ops →
    BoundedObjects (image (pre ++ ops)) → Closed (image pre) (p.prior.rows.map Prod.fst) →
    ∀ q, ∃ prior, Contents.readFile (image pre) id q = some prior ∧
      Readback (image (pre ++ ops)) p.row.next q (Payloads.update q prior edits)

theorem updated (blobs : Trial.Series dir [] xs batch) (same : xs.map Trial.raw = Trial.blobs edits)
    (issued : IssuedEdit dir v load ops a seed ids front name id "" none xs batch
      (Trial.expected edits) tail p) :
    Updated dir (xs.flatMap Trial.calls ++ tail) ops p edits id := by
  intro image pre stable host limit closed q
  obtain ⟨_,_,_,_,_,effect,_⟩ := issued
  obtain ⟨_,ok,saved,grow,_,root,tree,edit,_⟩ := (effect image pre stable host limit).1.2.2 closed
  have objects := Payloads.staged blobs ok (Fresh.empty _) saved
    (rest := []) (by simp [Payloads.Saved])
  rw [same,List.append_nil] at objects
  obtain ⟨_,old,hit⟩ := Payloads.result (patch := edits) rfl root grow objects edit q
  exact ⟨_,old,readback tree hit⟩

-- The command determines whether even an empty input needed a read.
-- The same edits determine the compilation, blob trials and readback.
def PatchReceipt (op : EditCommand) (path name id : String) (t : Trace)
    (reads : Bool) (parse : Bytes → Result Patch) :=
  (Command.edit op name id).consumes = reads ∧ op.parse = parse ∧
  ∃ dir data v load ops ids front p, ∃ (a : Dictionary) (seed : a.Seeded),
  ∃ edits batch tail, ∃ (xs : List Trial),
    let work := xs.flatMap Trial.calls ++ tail
    Success (.edit op name id) path t dir data v load work ops a seed ids front p ∧
    PatchDecision.Passed v name id ∧ parse data = .ok edits ∧ (edits.map Prod.fst).Nodup ∧
    Payloads.compile edits = (Trial.expected edits,Payloads.objects (Trial.blobs edits)) ∧
    Trial.Series dir [] xs batch ∧ xs.map Trial.raw = Trial.blobs edits ∧
    IssuedEdit dir v load ops a seed ids front name id "" none xs batch (Trial.expected edits) tail p ∧
    Updated dir work ops p edits id

theorem cli_patch (which : route args = some (path,Command.words (.edit op name id)))
    (run : Script.Runs (choose args) t 0) :
    PatchReceipt op path name id t (Command.edit op name id).consumes op.parse := by
  obtain ⟨dir,data,v,load,work,ops,ids,front,p,a,seed,ok,ran⟩ :=
    success (c := .edit op name id) rfl
      (fun data v => v.patch name id (fun _ => op.parse data)) (fun _ _ => rfl) which run
  obtain ⟨edits,batch,tail,⟨pass,parsed,_,pre,rfl,xs,rfl,blobs,same,_⟩,accepted,_⟩ :=
    PatchDecision.approved ran
  have ⟨_,_,_,_,_,opened,sent⟩ := ok
  have encoded (x) (h : x ∈ xs) : ∃ bytes, x.raw = tagged "blob" bytes := by
    have mem := List.mem_map_of_mem (f := Trial.raw) h
    rw [same] at mem
    obtain ⟨⟨_,_ | data⟩,_,eq⟩ := List.mem_filterMap.mp mem
    · contradiction
    · exact ⟨data,(Option.some.inj eq).symm⟩
  have issued := issued_edit opened pass.2.1 blobs encoded accepted sent
  exact ⟨rfl,rfl,dir,data,v,load,ops,ids,front,p,a,seed,edits,batch,tail,xs,ok,pass,parsed,
    EditCommand.distinct parsed,rfl,blobs,same,issued,updated blobs same issued⟩

theorem cli_snapshot (which : route args = some (path,["snapshot",name,id]))
    (run : Script.Runs (choose args) t 0) :
    PatchReceipt .snapshot path name id t true parsePatch :=
  cli_patch (op := .snapshot) which run

theorem cli_edit (put : Bool) (which : route args =
    some (path,[if put then "put" else "rm",name,id,key]))
    (run : Script.Runs (choose args) t 0) :
    PatchReceipt (if put then .put key else .rm key) path name id t put
      (fun data => .ok [(key,if put then some data else none)]) := by
  cases put
  · exact cli_patch (op := .rm key) which run
  · exact cli_patch (op := .put key) which run

end Tig.Tx
