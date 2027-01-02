import Reach

namespace Tig.Scan
open Probe Continuity

-- Keep the surrounding walks fixed when a nested loop reuses a
-- certificate from an earlier iteration, even across different roots.
def Within (dir : UInt32) (whole part : Trace) :=
  ∃ l r, whole = l ++ part ++ r ∧ Walk dir l ∧ Walk dir r

theorem Within.split {dir t a b} (atCall : Within dir t (a ++ b))
    (first : Walk dir a) (last : Walk dir b) : Within dir t a ∧ Within dir t b := by
  obtain ⟨l,r,rfl,left,right⟩ := atCall
  exact ⟨⟨l,b ++ r,by simp [List.append_assoc],left,last.join right⟩,
    ⟨l ++ a,r,by simp [List.append_assoc],left.join first,right⟩⟩

theorem Within.decoded {α dir t part id a} {parse : Bytes → Result α}
    (atCall : Within dir t part) (ok : Decoded dir [] id parse part (.ok a)) :
    ∃ raw, Read dir t id raw ∧ parse raw = .ok a := by
  obtain ⟨raw,got,digest,parsed⟩ := ok.success
  obtain ⟨l,r,rfl,left,right⟩ := atCall
  exact ⟨raw,⟨l,part,r,rfl,left,physical got,right,got.valid,digest⟩,parsed⟩

def Blobs (dir : UInt32) (t : Trace) (v : Visited) :=
  ∀ id ∈ v.blobs, Blob dir t id

def Valid (dir : UInt32) (t : Trace) (v : Visited) :=
  Blobs dir t v ∧ ∀ e ∈ v.buckets, Bucket dir t e

def Step {α} (dir : UInt32) (t : Trace) (step : Visited → α → Probe Visited)
    (inv : Visited → Prop) (checked : α → Prop) :=
  ∀ a x b part, Within dir t part → inv a →
    Script.Runs ((step a x).run dir) part (.ok b) → inv b ∧ checked x

theorem loop {α : Type} {dir t step inv check}
    (one : Step (α := α) dir t step inv check) {part before after} {xs : List α}
    (atCall : Within dir t part) (good : inv before)
    (run : Script.Runs ((xs.foldlM step before).run dir) part (.ok after)) :
    inv after ∧ ∀ x ∈ xs, check x := by
  induction xs generalizing before part with
  | nil => cases run; exact ⟨good,by simp⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨b,left,right,rfl,head,tail⟩ := split_run run
    obtain ⟨l,r⟩ := atCall.split (Probe.walk head) (Probe.walk tail)
    obtain ⟨next,first⟩ := one _ _ _ _ l good head
    obtain ⟨final,more⟩ := ih r next tail
    exact ⟨final,List.forall_mem_cons.mpr ⟨first,more⟩⟩

-- The inner fold must preserve the exact list of bucket edges.
theorem blobs (dir t edges) :
    Step dir t visitBlob (fun v => Blobs dir t v ∧ v.buckets = edges)
      (fun p => Blob dir t p.2) := by
  intro a item b part atCall good ok
  unfold visitBlob at ok
  split at ok
  · next hit =>
    cases ok
    exact ⟨good,good.1 _ (by simpa using hit)⟩
  · obtain ⟨_,_,_,rfl,skip,rest⟩ := split_run ok
    cases skip
    obtain ⟨data,got,_,rfl,read,done⟩ := split_run rest
    cases done
    simp only [List.nil_append,List.append_nil] at atCall
    obtain ⟨raw,file,parsed⟩ := atCall.decoded (parse := strip "blob") (Probe.decoded read)
    have cert : Blob dir t item.2 := ⟨raw,data,file,parsed⟩
    refine ⟨⟨?_,good.2⟩,cert⟩
    intro id mem
    simp at mem
    rcases mem with eq | old
    · simpa [eq] using cert
    · exact good.1 _ old

-- Only certify a new (slot, digest) pair after its last blob succeeds.
theorem buckets (dir t) : Step dir t visitBucket (Valid dir t) (Bucket dir t) := by
  intro a edge b part atCall good ok
  unfold visitBucket at ok
  split at ok
  · next hit =>
    cases ok
    exact ⟨good,good.2 _ (by simpa using hit)⟩
  · obtain ⟨_,_,_,rfl,skip,rest⟩ := split_run ok
    cases skip
    obtain ⟨items,loaded,visited,rfl,read,more⟩ := split_run rest
    simp only [List.nil_append] at atCall
    obtain ⟨left,right⟩ := atCall.split (Probe.walk read) (Probe.walk more)
    obtain ⟨raw,file,parsed⟩ := left.decoded (parse := fun raw => readBucket raw edge.1)
      (Probe.decoded read)
    obtain ⟨⟨seen,edges⟩,all⟩ := loop (before := { a with buckets := edge :: a.buckets })
      (blobs dir t (edge :: a.buckets)) right ⟨good.1,rfl⟩ more
    have cert : Bucket dir t edge := ⟨raw,items,file,parsed,all⟩
    refine ⟨⟨seen,?_⟩,cert⟩
    intro e mem
    rw [edges] at mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact cert
    · exact good.2 _ old

def visit (v : View) (a : Visited) (key : String) : Probe Visited := do
  let s ← v.root key
  s.tree.foldlM visitBucket a

theorem roots (dir t v) : Step dir t (visit v) (Valid dir t) (Root dir t) := by
  intro a key b part atCall good ok
  obtain ⟨s,loaded,visited,rfl,read,more⟩ := split_run ok
  obtain ⟨left,right⟩ := atCall.split (Probe.walk read) (Probe.walk more)
  obtain ⟨next,all⟩ := loop (buckets dir t) right good more
  unfold View.root at read
  split at read
  · obtain ⟨raw,file,parsed⟩ := left.decoded (parse := readSnapshot) (Probe.decoded read)
    exact ⟨next,raw,s,file,parsed,all⟩
  · cases read

theorem roots_walk {dir t v keys before out}
    (run : Script.Runs ((List.foldlM (visit v) before keys).run dir) t out) : Walk dir t :=
  Probe.walk run

theorem complete {dir t v keys final}
    (run : Script.Runs ((List.foldlM (visit v) {} keys).run dir) t (.ok final)) :
    Valid dir t final ∧ ∀ id ∈ keys, Root dir t id :=
  loop (roots dir t v) ⟨[],[],by simp,.still,.still⟩ (by simp [Valid,Blobs]) run

theorem audit {dir t v refs}
    (run : Script.Runs ((View.audit v).run dir) t (.ok refs)) :
    refs = v.refs ∧ (∀ e ∈ v.log, Root dir t e.next) ∧
      ∀ f, Stable dir f t → Closed f (v.rows.map Prod.fst) := by
  unfold View.audit at run
  obtain ⟨final,calls,_,rfl,visited,done⟩ := split_run run
  cases done
  rw [List.append_nil]
  obtain ⟨_,all⟩ := complete (v := v) (keys := unique (v.log.map Event.next)) visited
  have everyRoot : ∀ e ∈ v.log, Root dir calls e.next :=
    fun e h => all e.next (Audit.retained (List.mem_map_of_mem h))
  exact ⟨rfl,everyRoot,fun f stable => (closed_iff v f).mpr
    (fun e h => (everyRoot e h).backed stable)⟩

end Tig.Scan
