import Graph
import Patch

namespace Tig

abbrev Changes := List (String × Option String)
abbrev Dirty := List (String × Entries)

def setPath (m : Entries) (key : String) (value : Option String) : Entries :=
  let rest := m.filter (fun x => x.1 != key)
  match value with
  | none => rest
  | some id => (key,id) :: rest

theorem set_effect (m : Entries) (key : String) (value : Option String) (path : String) :
    (setPath m key value).lookup path = if path = key then value else m.lookup path := by
  have remove : (m.filter (fun x => x.1 != key)).lookup path =
      if path = key then none else m.lookup path := by
    induction m with
    | nil => simp
    | cons x xs ih =>
      rcases x with ⟨k,v⟩
      by_cases same : k = key <;> by_cases hit : path = k <;>
        simp [List.lookup, same, hit, ih] <;> grind
  cases value <;> simp [setPath,List.lookup,remove] <;> grind

def applyChanges (m : Entries) : Changes → Result Entries
  | [] => .ok m
  | (key,value)::tail =>
    if value.isNone && (m.lookup key).isNone then .error "unknown key"
    else applyChanges (setPath m key value) tail

-- Even a repeated operation on a key has a specified last effect.
theorem all_effects {before changes after} (ok : applyChanges before changes = .ok after)
    (path : String) :
    after.lookup path = (changes.reverse.lookup path).getD (before.lookup path) := by
  induction changes generalizing before with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    rw [applyChanges] at ok
    split at ok
    · contradiction
    · rw [ih ok, set_effect, List.reverse_cons, List.lookup_append]
      cases xs.reverse.lookup path <;> simp [List.lookup] <;> grind

def stagePatch (batch : Batch) : Patch → Probe (Changes × Batch)
  | [] => pure ([],batch)
  | (k,none)::xs => do
    let (tail,b) ← stagePatch batch xs
    return ((k,none)::tail,b)
  | (k,some data)::xs => do
    let (id,more) ← stage batch (tagged "blob" data)
    let (tail,b) ← stagePatch more xs
    return ((k,some id)::tail,b)

-- Fetch in path order, defer authentication until all keys pass validation.
def prefetch (tree : Entries) (batch inputs : Batch) (change : String × Option String) :
    Probe Batch := do
  let some id := tree.lookup (slot change.1) | return inputs
  if (inputs.lookup id).isSome then return inputs
  return (id, ← fetch batch id) :: inputs

def original (tree : Entries) (inputs : Batch) (tag : String) : Result Entries := do
  let some id := tree.lookup tag | return []
  let some bytes := inputs.lookup id | throw "missing object"
  readBucket (← verified id bytes) tag

def rebuild (tree : Entries) (inputs : Batch) (changes : Changes) : Result Dirty := do
  if !changes.all (fun e => validPath e.1) then throw "invalid key"
  let tags := unique (changes.map fun e => slot e.1)
  let dirty ← tags.mapM (fun tag => do return (tag, ← original tree inputs tag))
  dirty.mapM fun pair => do
    let edits := changes.filter (fun e => slot e.1 == pair.1)
    let entries ← applyChanges pair.2 edits
    return (pair.1,sortedByKey entries)

def saveBucket (state : Entries × Batch) (part : String × Entries) :
    Probe (Entries × Batch) := do
  let (tree,batch) := state
  let (tag,items) := part
  if items.isEmpty then return (setPath tree tag none, batch)
  checkBlobs batch items
  let (id,more) ← stage batch (bucket items)
  return (setPath tree tag (some id), more)

def View.edit (v : View) (name expected other : String) (required : Option String)
    (batch : Batch) (changes : Changes) : Probe Proposal := do
  let root ← v.root expected
  let inputs ← changes.foldlM (prefetch root.tree batch) []
  let dirty ← Probe.lift (rebuild root.tree inputs changes)
  let (tree,more) ← dirty.foldlM saveBucket (root.tree,batch)
  let updated := sortedByKey tree
  for (tag,id) in updated do
    let _ ← child more tag id
  let (key,all) ← stage more (snapshot ⟨expected,other,updated⟩)
  if required.any (· != key) then .fail "conflict"
  prepare v all ⟨name,expected,key⟩ required

def View.patch (v : View) (name expected : String) (parse : Unit → Result Patch) :
    Probe Proposal := do
  v.expect name expected
  let edits ← Probe.lift (parse ())
  let (changes,batch) ← stagePatch [] edits
  v.edit name expected "" none batch changes

theorem patch_stale (v : View) (name id : String) (parse : Unit → Result Patch)
    (ok : hexWord 64 id = true) (moved : head name v.log ≠ some id) :
    v.patch name id parse = .fail "conflict" := by
  unfold View.patch
  rw [preflight_stale _ _ _ ok moved]
  rfl

#guard (match applyChanges [("a","old"),("b","keep")] [("c",some "new"),("a",none)] with
  | .ok xs => xs == [("c","new"),("b","keep")] | _ => false)

end Tig
