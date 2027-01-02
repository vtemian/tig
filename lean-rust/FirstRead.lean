import Placement

namespace Tig

private theorem next_probe {α β} {files p} {k : α → Probe β} {a result}
    (h : Probe.inspect files (p : Probe α) = .ok a)
    (tail : Probe.inspect files (k a) = result) :
    Probe.inspect files (p >>= k) = result := by
  rw [Probe.inspect_bind,h]
  exact tail

def expectedRead : Option Bytes → Result Bytes
  | none => .error "unknown key"
  | some data => .ok data

-- Both a deleted last entry and a deleted path in a surviving bucket
-- must produce the normal missing-key diagnostic, never "missing object".
theorem Located.query {f g} {tree : Snapshot} {key path data w}
    (whereAt : Located f tree.tree path (Option.map blobKey data))
    (auth : Authenticated f key tree) (closed : TreeBacked f key)
    (payloadOnDisk : ∀ bs, data = some bs → Backed f [] (blobKey bs) (tagged "blob" bs))
    (inj : Function.Injective utf8) (limit : BoundedObjects f)
    (keep : Extends f g) (pub : seen (View.log w) key = true) :
    Probe.inspect g (w.cat key path) = expectedRead data := by
  obtain ⟨s,a,edges⟩ := closed
  have eq := a.same auth
  subst s
  have root : Probe.inspect g (w.root key) = .ok tree := by
    simpa [View.root,pub] using readable_root (keep.auth auth)
  unfold View.cat
  apply next_probe root
  rcases whereAt with ⟨missing,deleted⟩ | ⟨b,items,edge,obj,hit⟩
  · cases data with
    | none => simp only [missing]; rfl
    | some => contradiction
  · obtain ⟨other,raw,decode,_⟩ := edges (slot path,b) (lookup_member edge)
    have same := bucket_equal inj (raw.unique obj) (raw.size limit)
    subst other
    have read : Probe.inspect g (child [] (slot path) b) = .ok items := by
      apply Probe.chain (readable_object (keep.backed obj))
      exact (Probe.inspect_lift _ _).trans decode
    simp only [edge]
    apply next_probe read
    cases data with
    | some bytes =>
      have keys := (bucket_inverse decode).2.1.keys
      have actual : items.lookup path = some (blobKey bytes) := member_lookup keys hit
      simp only [actual]
      exact readable_blob (keep.backed (payloadOnDisk bytes rfl))
    | none =>
      have gone : items.lookup path = none :=
        List.lookup_eq_none_iff.mpr fun p mem => bne_iff_ne.mpr (hit p mem)
      simp only [gone]
      rfl

theorem patch_query {f v name expected parse p edits path data g w}
    (old : ClosedLog f (View.log v))
    (planned : Probe.inspect f (View.patch v name expected parse) = .ok p)
    (parsed : parse () = .ok edits) (keys : (edits.map Prod.fst).Nodup)
    (request : (path,data) ∈ edits)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch))
    (keep : Extends (overlay f p.batch) g) (pub : seen (View.log w) p.row.next = true) :
    Probe.inspect g (w.cat p.row.next path) = expectedRead data := by
  have ready := patch_ready old planned inj limit
  obtain ⟨_,_,h⟩ := Probe.sequence planned
  obtain ⟨xs,read,h⟩ := Probe.sequence h
  rw [Probe.inspect_lift,parsed] at read
  cases read
  obtain ⟨⟨changes,b⟩,stage,edit⟩ := Probe.sequence h
  have parent : TreeBacked f expected := by
    obtain ⟨_,root,_⟩ := Probe.sequence edit
    apply old.published
    by_cases found : seen v.log expected = true
    · exact found
    rw [published_only v expected (Bool.eq_false_iff.mpr found)] at root
    contradiction
  obtain ⟨fresh,_,same⟩ := patch_fresh (.empty _) stage
  obtain ⟨mem,stored⟩ := staged_values (.empty _) stage (path,data) request
  have loc := edit_effect fresh parent edit inj limit (same.symm ▸ keys) mem
  have sub := (edit_closed fresh parent edit inj limit).2.1
  apply Located.query loc ready.target ready.tree _ inj limit keep pub
  exact fun bs eq => (ready.fresh.grows sub).backed (stored bs eq)

def catReply (data : Option Bytes) : Result Plan :=
  match data with
  | some bytes => .ok (.answer bytes)
  | none => .error "unknown key"

-- No previous cat, successful reopen, or prevalidated output manifest
-- is assumed. The value in the decoded input determines the later answer.
theorem patch_after_restart {p : Proposal} {dir t reply start f v name expected parse edits path data i d l g}
    (opened : Probe.inspect f openView = .ok v)
    (old : ClosedLog f v.log)
    (planned : Probe.inspect f (v.patch name expected parse) = .ok p)
    (parsed : parse () = .ok edits) (keys : (edits.map Prod.fst).Nodup)
    (request : (path,data) ∈ edits)
    (inj : Function.Injective utf8) (fits : ShortStrings) (limit : BoundedObjects (overlay f p.batch))
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply))
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives)))
    {fd trace result} (names : Probe.Names g)
    (run : Script.Runs (Probe.run fd (catPlan p.row.next path)) trace result)
    (io : Probe.Reads fd g trace) :
    reply = idLine p.row.next ∧ result = catReply data := by
  have ready := patch_ready old planned inj limit
  have admitted := ready.admitted fits (.inr opened) old
  have sep := ready.fresh.separate
  obtain ⟨_,_,_,synced⟩ := acknowledged_image sep ack start
  have image := admitted.installs (by rw [ready.prior]; exact old)
  obtain ⟨w,chosen,disk,_⟩ := restart_recovery later (by rw [synced]; exact image)
    (by rw [synced]; exact image) survives saved file
  obtain ⟨sessions,keep,_⟩ := later.projects
  obtain ⟨out,mem,_⟩ := no_lost_receipt ack sep sessions survives
  have pub : seen w.log p.row.next = true := by
    rw [chosen]
    exact List.any_eq_true.mpr ⟨p.event,mem,by simp [Proposal.event,Row.attach]⟩
  have read := patch_query old planned parsed keys request inj limit (keep.trans saved) pub
  refine ⟨out,?_⟩
  rw [← Probe.reads_refine _ names run io]
  apply next_probe (open_iff.mpr disk)
  rw [Probe.inspect_bind,read]
  cases data <;> rfl

end Tig
