import Std.Data.TreeSet
import Ledger
import Segments

namespace Tig

def sortedByKey {α : Type} (m : List (String × α)) :=
  m.mergeSort (fun a b => a.1 ≤ b.1)

def unique (xs : List String) : List String := xs.eraseDups.mergeSort

def View.root (v : View) (key : String) : Probe Snapshot :=
  if seen v.log key then loadSnapshot [] key else .fail "unpublished snapshot"

def child (batch : Batch) (tag key : String) : Probe Entries := do
  .lift (readBucket (← loadObject batch key) tag)

namespace Packed

-- Decode authenticated bucket bytes in place. A staged object already
-- has list storage, so preserve the original decision there.
def group (batch : Batch) (tag key : String) : Probe Entries :=
  if !hexWord 64 key then .fail "invalid object ID"
  else match batch.lookup key with
    | some data => do
      let bytes ← Probe.lift (verified key data)
      .lift (readBucket bytes tag)
    | none => .read key fun
      | none => .fail "missing object"
      | some a =>
        if addressBytes a = key then .lift (bucketAt a tag)
        else .fail "object digest mismatch"

@[csimp] theorem compiled_child : child = group := by
  funext batch tag key
  unfold group child loadObject fetch probeFile
  split
  · rfl
  · cases b : batch.lookup key with
    | some data => rfl
    | none =>
      apply congrArg (Probe.read key)
      funext reply
      cases reply with
      | none => rfl
      | some a =>
        by_cases good : address (unpack a) = key <;>
          simp [addressBytes,bucketAt_exact,good,Probe.thenDo,verified,Probe.lift,Pure.pure]

end Packed

def payload (batch : Batch) (id : String) : Probe Bytes := do
  .lift (strip "blob" (← loadObject batch id))

def View.cat (v : View) (key path : String) : Probe Bytes := do
  let root ← v.root key
  let some childID := root.tree.lookup (slot path) | .fail "unknown key"
  let items ← child [] (slot path) childID
  let some id := items.lookup path | .fail "unknown key"
  payload [] id

def checkBlobs (batch : Batch) (entries : Entries) : Probe Unit :=
  entries.forM fun item => do
    let _ ← payload batch item.2
    pure ()

def View.entries (v : View) (key : String) : Probe Entries := do
  let root ← v.root key
  let groups ← root.tree.mapM fun pair => do
    let items ← child [] pair.1 pair.2
    checkBlobs [] items
    return items
  return sortedByKey groups.flatten

structure Visited where
  buckets : List (String × String) := []
  blobs : Std.TreeSet String := {}

def visitBlob (visited : Visited) (item : String × String) : Probe Visited := do
  if visited.blobs.contains item.2 then return visited
  let _ ← payload [] item.2
  return { visited with blobs := visited.blobs.insert item.2 }

-- Deduplication is by (slot, digest), never by digest alone.
def visitBucket (visited : Visited) (edge : String × String) : Probe Visited := do
  if visited.buckets.contains edge then return visited
  let items ← child [] edge.1 edge.2
  items.foldlM visitBlob { visited with buckets := edge :: visited.buckets }

def View.refs (v : View) : Entries :=
  (unique (v.log.map Event.name)).filterMap fun name =>
    (head name v.log).map fun key => (name,key)

def View.audit (v : View) : Probe Entries := do
  let roots := unique (v.log.map Event.next)
  let _ ← roots.foldlM (fun visited key => do
    let s ← v.root key
    s.tree.foldlM visitBucket visited) ({} : Visited)
  return v.refs

theorem published_only (v : View) (key : String) (h : seen v.log key = false) :
    v.root key = .fail "unpublished snapshot" := by simp [View.root,h]

def Backed (f : Probe.Files) (batch : Batch) (key : String) (bytes : Bytes) :=
  hexWord 64 key = true ∧ address bytes = key ∧
  (batch.lookup key = some bytes ∨ (batch.lookup key = none ∧ f key = some bytes))

theorem load_backed {f batch key bytes}
    (h : Probe.inspect f (loadObject batch key) = .ok bytes) :
    Backed f batch key bytes := by
  unfold loadObject fetch probeFile at h
  by_cases id : hexWord 64 key = true
  · cases stored : batch.lookup key with
    | some data =>
      by_cases eq : address data = key <;>
        simp [id,stored,Probe.thenDo,Bind.bind,Probe.lift,verified,eq] at h
      cases h
      exact ⟨id,eq,.inl stored⟩
    | none =>
      simp [id,stored] at h
      cases disk : f key with
      | none => simp [disk,Bind.bind,Except.bind] at h
      | some data =>
        simp [disk,Bind.bind,Except.bind,verified] at h
        unfold Backed
        split at h <;> grind
  · simp [id,Bind.bind,Probe.thenDo] at h

theorem payload_exact {f batch id bytes}
    (h : Probe.inspect f (payload batch id) = .ok bytes) :
    Backed f batch id (tagged "blob" bytes) := by
  simp [payload] at h
  cases r : Probe.inspect f (loadObject batch id) with
  | error e => simp [r,Bind.bind,Except.bind] at h
  | ok data =>
    simp [r,Bind.bind,Except.bind] at h
    rw [← tag_sound h]
    exact load_backed r

theorem visit_covers {seen item f out}
    (h : Probe.inspect f (visitBlob seen item) = .ok out) :
    out.blobs.contains item.2 ∧
      (seen.blobs.contains item.2 ∨ ∃ bytes, Backed f [] item.2 (tagged "blob" bytes)) := by
  unfold visitBlob at h
  split at h
  · next yes => simp at h; cases h; exact ⟨yes,.inl yes⟩
  · simp at h
    cases r : Probe.inspect f (payload [] item.2) with
    | error e => simp [r,Bind.bind,Except.bind] at h
    | ok data =>
      simp [r,Bind.bind,Except.bind] at h
      cases h
      exact ⟨by simp, .inr ⟨_,payload_exact r⟩⟩

theorem Probe.sequence {α β} {files} {p : Probe α} {k : α → Probe β} {b}
    (h : Probe.inspect files (p >>= k : Probe β) = .ok b) :
    ∃ a : α, Probe.inspect files p = .ok a ∧ Probe.inspect files (k a) = .ok b := by
  rw [Probe.inspect_bind] at h
  cases eq : Probe.inspect files p with
  | error e => simp [eq,Bind.bind,Except.bind] at h
  | ok a => exact ⟨a,rfl,by rw [eq] at h; exact h⟩

theorem cat_path {v : View} {f root path data}
    (h : Probe.inspect f (v.cat root path) = .ok data) :
    seen v.log root = true ∧ ∃ s b items id,
      Probe.inspect f (v.root root) = .ok s ∧ s.tree.lookup (slot path) = some b ∧
      Probe.inspect f (child [] (slot path) b) = .ok items ∧ items.lookup path = some id ∧
      Backed f [] id (tagged "blob" data) := by
  unfold View.cat at h
  obtain ⟨s,r,rest⟩ := Probe.sequence h
  have pub : seen v.log root = true := by
    by_cases absent : seen v.log root = true
    · exact absent
    rw [published_only v root (Bool.eq_false_iff.mpr absent)] at r
    contradiction
  cases bucketID : s.tree.lookup (slot path) with
  | none => simp [bucketID] at rest
  | some b =>
    simp only [bucketID] at rest
    obtain ⟨items,c,body⟩ := Probe.sequence rest
    cases blobID : items.lookup path with
    | none => simp [blobID] at body
    | some id =>
      simp only [blobID] at body
      exact ⟨pub,s,b,items,id,r,bucketID,c,blobID,payload_exact body⟩

end Tig
