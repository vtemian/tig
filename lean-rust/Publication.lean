import Closure

namespace Tig

def ClosedLog (f : Probe.Files) (j : Journal) := ∀ e ∈ j, TreeBacked f e.next

theorem ClosedLog.grow {f g j} (closed : ClosedLog f j) (keep : Extends f g) :
    ClosedLog g j := fun e mem => keep.tree (closed e mem)

theorem ClosedLog.published {f j id} (closed : ClosedLog f j) (pub : seen j id = true) :
    TreeBacked f id := by
  obtain ⟨e,mem,hit⟩ := List.any_eq_true.mp pub
  rw [← beq_iff_eq.mp hit]
  exact closed e mem

structure Ready (f : Probe.Files) (v : View) (p : Proposal) : Prop where
  prior : p.prior = v
  fresh : Fresh f p.batch
  target : Authenticated (overlay f p.batch) p.row.next p.target
  tree : TreeBacked (overlay f p.batch) p.row.next
  name : validRef p.row.name = true

theorem init_ready {f p} (ok : Probe.inspect f init = .ok p)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch)) :
    Ready f .blank p := by
  obtain ⟨⟨id,b⟩,s,h⟩ := Probe.sequence ok
  obtain ⟨_,fresh,_,obj⟩ := reserved (.empty f) s
  obtain ⟨prior,row,batch,_,read⟩ := prepare_link h
  rw [batch] at limit
  have eq := snapshot_equal inj ((snapshot_link read).1.unique obj) ((snapshot_link read).1.flush.size limit)
  have auth : Authenticated (overlay f p.batch) p.row.next p.target := by
    rw [batch,row]
    exact flush_snapshot read
  refine ⟨prior,batch.symm ▸ fresh,auth,⟨p.target,auth,?_⟩,prepare_name h⟩
  rw [eq]
  simp

theorem fork_ready {f v name id p} (closed : ClosedLog f (View.log v)) (existsLog : v.log ≠ [])
    (ok : Probe.inspect f (fork v name id) = .ok p) : Ready f v p := by
  obtain ⟨prior,row,batch,_,read⟩ := prepare_link ok
  have valid := (authorized _ _ _).mp p.allowed |>.2.2
  rw [prior,row] at valid
  have seenID : seen v.log id = true := by
    simpa [Tig.valid,eligible,Row.attach,existsLog,show "".isEmpty = true from rfl] using valid
  constructor
  · exact prior
  · rw [batch]; exact .empty _
  · rw [row,batch]; exact flush_snapshot read
  · rw [row,batch]; exact closed.published seenID
  · exact prepare_name ok

theorem edit_ready {f v name expected incoming g batch changes p}
    (closed : ClosedLog f (View.log v)) (fresh : Fresh f batch)
    (ok : Probe.inspect f (View.edit v name expected incoming g batch changes) = .ok p)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch)) :
    Ready f v p := by
  have pub : seen v.log expected = true := by
    obtain ⟨s,root,_⟩ := Probe.sequence ok
    by_cases absent : seen v.log expected = true
    · exact absent
    rw [published_only v expected (Bool.eq_false_iff.mpr absent)] at root
    contradiction
  obtain ⟨tree,_,auth,valid⟩ := edit_closed fresh (closed.published pub) ok inj limit
  obtain ⟨good,prior,_⟩ := edit_fresh fresh ok
  exact ⟨prior,good,auth,tree,valid⟩

theorem patch_ready {f v name expected parse p} (closed : ClosedLog f (View.log v))
    (ok : Probe.inspect f (View.patch v name expected parse) = .ok p)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch)) :
    Ready f v p := by
  obtain ⟨_,_,h⟩ := Probe.sequence ok
  obtain ⟨_,_,h⟩ := Probe.sequence h
  obtain ⟨⟨_,_⟩,patch,h⟩ := Probe.sequence h
  exact edit_ready closed (patch_fresh (.empty _) patch).1 h inj limit

theorem merge_ready {f v name expected incoming g p} (closed : ClosedLog f (View.log v))
    (ok : Probe.inspect f (View.mergeInto v name expected incoming g) = .ok p)
    (inj : Function.Injective utf8) (limit : BoundedObjects (overlay f p.batch)) :
    Ready f v p := by
  unfold View.mergeInto at ok
  obtain ⟨_,_,h⟩ := Probe.sequence ok
  split at h
  · contradiction
  · obtain ⟨_,_,h⟩ := Probe.sequence h
    obtain ⟨_,_,h⟩ := Probe.sequence h
    obtain ⟨_,_,h⟩ := Probe.sequence h
    obtain ⟨_,_,h⟩ := Probe.sequence h
    obtain ⟨_,_,h⟩ := Probe.sequence h
    obtain ⟨_,_,h⟩ := Probe.sequence h
    exact edit_ready closed (.empty _) h inj limit

def Proposal.nextView (p : Proposal) : View :=
  ⟨p.prior.rows ++ [(p.row,p.target)],p.replayable,.make _⟩

theorem Proposal.nextLog (p : Proposal) : p.nextView.log = installed p := by
  simp [View.log,nextView,events,bindEvent,installed,event]

theorem Ready.closed {f v p} (good : Ready f v p) (old : ClosedLog f v.log) :
    ClosedLog (overlay f p.batch) (installed p) := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact good.tree
  · rw [good.prior] at earlier
    exact old.grow (good.fresh.preserves (.refl _)) e earlier

theorem Ready.grounded {f v p} (good : Ready f v p) (old : Grounded f v.rows) :
    Grounded (overlay f p.batch) p.nextView.rows := by
  intro pair mem
  rcases List.mem_append.mp mem with before | last
  · rw [good.prior] at before
    exact (good.fresh.preserves (.refl _)).auth (old pair before)
  · obtain rfl := List.mem_singleton.mp last
    exact good.target

-- Fresh reopen of the exact journal installed by this writer. No premise
-- about the success of the reader, or about a particular cache state.
theorem Ready.recover {f g v p} (good : Ready f v p) (old : ClosedLog f v.log)
    (base : Grounded f v.rows) (fits : Fits "") (rows : Encodable "" (p.nextView.rows.map Prod.fst))
    (journal : g "journal" = some p.bytes) (objects : Extends (overlay f p.batch) g) :
    Probe.inspect g recoverPlan = .ok (.answer (jsonObject p.nextView.refs)) := by
  apply recover_iff.mpr
  refine ⟨p.nextView,⟨p.bytes,journal,?_,?_⟩,?_,rfl⟩
  · simpa [Proposal.nextView,Proposal.bytes] using log_exact fits rows
  · exact fun pair mem => objects.auth (good.grounded base pair mem)
  · rw [Proposal.nextLog]
    exact (good.closed old).grow objects

end Tig
