import Reservation

namespace Tig

def BlobBacked (f : Probe.Files) (id : String) : Prop :=
  ∃ data, Backed f [] id (tagged "blob" data)

-- The slot is part of the obligation even for an already visited digest.
def BucketBacked (f : Probe.Files) (edge : String × String) : Prop :=
  ∃ items, Backed f [] edge.2 (bucket items) ∧
    readBucket (bucket items) edge.1 = .ok items ∧ items ≠ [] ∧
    ∀ item ∈ items, slot item.1 = edge.1 ∧ BlobBacked f item.2

def TreeBacked (f : Probe.Files) (key : String) : Prop :=
  ∃ s, Authenticated f key s ∧ ∀ edge ∈ s.tree, BucketBacked f edge

namespace Audit

private def Blobs (f : Probe.Files) (v : Visited) :=
  ∀ id ∈ v.blobs, BlobBacked f id

private def Good (f : Probe.Files) (v : Visited) :=
  Blobs f v ∧ ∀ edge ∈ v.buckets, BucketBacked f edge

-- A step may reuse an old certificate or check a new edge against f.
private def Step {α} (f : Probe.Files) (step : Visited → α → Probe Visited)
    (inv : Visited → Prop) (checked : α → Prop) :=
  ∀ a x b, inv a → Probe.inspect f (step a x) = .ok b → inv b ∧ checked x

private theorem walk {α : Type} {f} {step : Visited → α → Probe Visited} {inv checked}
    (one : Step f step inv checked) {before after} {xs : List α} (good : inv before)
    (ok : Probe.inspect f (xs.foldlM step before) = .ok after) :
    inv after ∧ ∀ x ∈ xs, checked x := by
  induction xs generalizing before with
  | nil => cases ok; exact ⟨good,by simp⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨b,first,more⟩ := Probe.sequence ok
    obtain ⟨next,head⟩ := one _ _ _ good first
    obtain ⟨final,tail⟩ := ih next more
    exact ⟨final,by simpa using And.intro head tail⟩

-- The bucket itself is not certified until the entire inner fold succeeds.
private theorem blobStep (f : Probe.Files) (edges : Entries) :
    Step f visitBlob (fun v => Blobs f v ∧ v.buckets = edges)
      (fun item => BlobBacked f item.2) := by
  intro a item b good ok
  unfold visitBlob at ok
  split at ok
  · next hit =>
    cases ok
    exact ⟨good,good.1 _ (by simpa using hit)⟩
  · obtain ⟨_,_,tail⟩ := Probe.sequence ok
    obtain ⟨data,read,done⟩ := Probe.sequence tail
    cases done
    have cert : BlobBacked f item.2 := ⟨data,payload_exact read⟩
    refine ⟨⟨?_,good.2⟩,cert⟩
    intro id mem
    simp at mem
    rcases mem with eq | old
    · simpa [eq] using cert
    · exact good.1 _ old

private theorem bucketStep (f : Probe.Files) :
    Step f visitBucket (Good f) (BucketBacked f) := by
  intro a edge b good ok
  unfold visitBucket at ok
  split at ok
  · next hit =>
    cases ok
    exact ⟨good,good.2 _ (by simpa using hit)⟩
  · obtain ⟨_,_,tail⟩ := Probe.sequence ok
    obtain ⟨items,read,more⟩ := Probe.sequence tail
    obtain ⟨raw,stored,decode⟩ := Probe.sequence read
    rw [Probe.inspect_lift] at decode
    obtain ⟨same,_,nonempty,slots⟩ := bucket_inverse decode
    obtain ⟨⟨blobs,edges⟩,all⟩ :=
      walk (before := { a with buckets := edge :: a.buckets })
        (blobStep f (edge :: a.buckets)) ⟨good.1,rfl⟩ more
    have cert : BucketBacked f edge := by
      subst raw
      exact ⟨items,load_backed stored,decode,nonempty,fun item h => ⟨slots item h,all item h⟩⟩
    refine ⟨⟨blobs,?_⟩,cert⟩
    intro e mem
    rw [edges] at mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact cert
    · exact good.2 _ old

private theorem rootStep (f : Probe.Files) (v : View) :
    Step f (fun a key => do
      let s ← v.root key
      s.tree.foldlM visitBucket a) (Good f) (TreeBacked f) := by
  intro a key b good ok
  obtain ⟨s,read,more⟩ := Probe.sequence ok
  obtain ⟨next,all⟩ := walk (bucketStep f) good more
  unfold View.root at read
  split at read
  · exact ⟨next,s,snapshot_auth read,all⟩
  · contradiction

private theorem retain (key : String) (xs acc : List String) (h : key ∈ xs ∨ key ∈ acc) :
    key ∈ List.eraseDupsBy.loop (· == ·) xs acc := by
  induction xs generalizing acc with
  | nil => simpa [List.eraseDupsBy.loop] using h
  | cons x xs ih =>
    rw [List.eraseDupsBy.loop]
    split
    · next hit =>
      apply ih
      simp at h hit
      grind
    · apply ih
      simp at h ⊢
      grind

theorem retained {xs : List String} {key : String} (h : key ∈ xs) :
    key ∈ unique xs := by
  unfold unique
  rw [List.mem_mergeSort]
  exact retain key xs [] (.inl h)

end Audit

-- Every publication, including every superseded head, has a complete tree.
theorem audit_all {f v refs} (ok : Probe.inspect f (View.audit v) = .ok refs) :
    refs = v.refs ∧ ∀ event ∈ v.log, TreeBacked f event.next := by
  unfold View.audit at ok
  obtain ⟨_,visited,done⟩ := Probe.sequence ok
  have empty : Audit.Good f {} := by simp [Audit.Good, Audit.Blobs]
  obtain ⟨_,all⟩ := Audit.walk (Audit.rootStep f v) empty visited
  cases done
  exact ⟨rfl,fun _ h => all _ (Audit.retained (List.mem_map_of_mem h))⟩

theorem audit_rows {f v refs} (ground : Grounded f v.rows)
    (ok : Probe.inspect f (View.audit v) = .ok refs) :
    ∀ pair ∈ v.rows, ∀ edge ∈ pair.2.tree, BucketBacked f edge := by
  intro pair mem
  have pub : bindEvent pair ∈ v.log :=
    List.mem_map_of_mem (List.mem_reverse.mpr mem)
  obtain ⟨s,auth,edges⟩ := (audit_all ok).2 _ pub
  change Authenticated f pair.1.next s at auth
  have old := ground pair mem
  have disk := auth.1
  rw [old.1] at disk
  have read := auth.2.2
  rw [← Option.some.inj disk,old.2.2] at read
  rw [Except.ok.inj read]
  exact edges

-- A common file map ties the two traversals together while the lock is held.
theorem Probe.real_audit {dir t u v refs f} (names : Probe.Names f)
    (start : Script.Runs (Probe.run dir openView) t (.ok v)) (first : Probe.Reads dir f t)
    (check : Script.Runs (Probe.run dir (View.audit v)) u (.ok refs)) (second : Probe.Reads dir f u) :
    refs = v.refs ∧ f "journal" = some (encodeLog (v.rows.map Prod.fst)) ∧ v.rows ≠ [] ∧
      Grounded f v.rows ∧ ∀ pair ∈ v.rows, ∀ edge ∈ pair.2.tree, BucketBacked f edge := by
  obtain ⟨journal,present,ground,_⟩ := Probe.real_replay names start first
  have ok := Probe.reads_refine _ names check second
  exact ⟨(audit_all ok).1,journal,present,ground,audit_rows ground ok⟩

end Tig
