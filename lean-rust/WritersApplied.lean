import EditsApplied

namespace Tig.Numbered.Grant
open Graph Dictionary

theorem genesis {dir t f p} (ok : Admitted f p) (closed : ClosedLog f p.prior.log)
    (limit : BoundedObjects (overlay f p.batch))
    (run : Script.Runs (Tig.init.run dir) t (.ok p))
    (stable : Probe.Stable dir f t) : Certified dir t f p := by
  unfold Tig.init at run
  obtain ⟨⟨key,b⟩,first,last,rfl,step,tail⟩ := Probe.split_run run
  obtain ⟨_,files,row,_⟩ := Probe.target tail
  let x : Trial := ⟨[],snapshot {},p.row.next,first,p.batch⟩
  have ran : Trial.Ran dir x := by unfold x; rw [row,files]; exact step
  have hash : p.row.next = address (snapshot {}) := (Trial.proposed ran).1
  have clean := (stable.split (Probe.walk step) (Probe.walk tail)).1
  intro a seed
  obtain ⟨d,more,all⟩ := evidence ok closed limit a seed
  refine ⟨d,more,fun c keep => ?_⟩
  obtain ⟨sc,h⟩ := all c keep
  obtain ⟨_,src,_⟩ := h.target
  have layout := matches_tip (a := c) (g := overlay f p.batch) (db := base c sc f p)
    (s := {}) (snapshot_exact {} ok.2.2.1 ok.2.2.1 rfl (by simp [Ordered])) (by simp) (by simp)
  obtain ⟨hit,made⟩ := advance ran src.1 clean (Extends.refl _) h.initial rfl layout
  refine ⟨sc,witness (xs := [x]) (ms := [tip {}]) h (.cons ran (.nil _)) ?_ rfl ?_ made hit⟩
  · simp [x]
  · simp [Permit.Layout.Valid,tip,shape,hash]

theorem branch {dir name id t f p} (ok : Admitted f p) (closed : ClosedLog f p.prior.log)
    (limit : BoundedObjects (overlay f p.batch)) (disk : OnDisk f p.prior)
    (run : Script.Runs ((fork p.prior name id).run dir) t (.ok p)) : Certified dir t f p := by
  obtain ⟨_,empty,row,_⟩ := Probe.target run
  have nonempty : p.prior.log ≠ [] := by
    simpa [View.log,events] using (opened (open_iff.mpr disk)).2.1
  have valid := (authorized _ _ _).mp p.allowed |>.2.2
  have published : seen p.prior.log p.row.next = true := by
    rw [row] at valid ⊢
    simpa [Tig.valid,eligible,Row.attach,nonempty,show "".isEmpty = true from rfl] using valid
  intro a seed
  obtain ⟨d,more,all⟩ := evidence ok closed limit a seed
  refine ⟨d,more,fun c keep => ?_⟩
  obtain ⟨sc,h⟩ := all c keep
  have present : Present c (base c sc f p) p.row.next := by
    apply (Layers.membership _ _ _ _).1
    obtain ⟨e,mem,hit⟩ := List.any_eq_true.mp published
    have occurs : c.code p.row.next ∈
        (entries (c.index sc) p.prior.rows.reverse).map Entry.next := by
      rw [next_codes sc]
      exact List.mem_map.mpr ⟨e,mem,congrArg c.code (beq_iff_eq.mp hit)⟩
    obtain ⟨r,belongs,eq⟩ := List.mem_map.mp occurs
    exact List.any_eq_true.mpr ⟨r,belongs,beq_iff_eq.mpr eq.symm⟩
  refine ⟨sc,witness (xs := []) (ms := []) h ?_ (List.nil_sublist _) rfl (by simp) ?_ present⟩
  · rw [empty]; exact .nil _
  · simpa [empty] using h.initial

private theorem reading {dir t f p} {work : View → Probe Proposal}
    (disk : OnDisk f p.prior)
    (run : Script.Runs (Probe.run dir (do return Plan.publish (← work (← openView)))) t
      (.ok (.publish p))) (reads : Probe.Reads dir f t)
    (checked : ∀ u, Script.Runs ((work p.prior).run dir) u (.ok p) →
      Probe.Stable dir f u → Certified dir u f p) : Certified dir t f p := by
  obtain ⟨v,_,_,rfl,start,tail⟩ := Probe.split_run run
  obtain ⟨before,after⟩ := reads.split (Probe.walk start)
  have again := Probe.reads_refine _ (names_consistent f) start before
  have eq := Except.ok.inj (again.symm.trans (open_iff.mpr disk))
  subst v
  obtain ⟨_,_,_,rfl,first,tail⟩ := Probe.split_run tail
  cases tail
  have clean := (after.split (Probe.walk first)).1.stable
  exact (checked _ first clean).within
    ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))

theorem planner {dir t p f data} {c : Command}
    (run : Script.Runs ((c.plan data).run dir) t (.ok (.publish p)))
    (reads : Probe.Reads dir f t)
    (healthy : ∀ v, Probe.inspect f openView = .ok v → ClosedLog f v.log)
    (limit : BoundedObjects (overlay f p.batch)) :
    Admitted f p ∧ Certified dir t f p := by
  obtain ⟨v,built⟩ := Command.produced (Probe.reads_refine _ (names_consistent f) run reads)
  have old : ClosedLog f v.log := by
    cases built with
    | init => simp [ClosedLog,View.log,events,View.blank]
    | branch disk _ | edit disk _ | merge disk _ => exact healthy _ (open_iff.mpr disk)
  obtain ⟨ready,ok,_⟩ := built.certified old limit
  have prior := ready.prior
  have closed : ClosedLog f p.prior.log := prior.symm ▸ old
  refine ⟨ok,?_⟩
  cases built with
  | init =>
    rw [Command.plan] at run
    obtain ⟨_,_,_,rfl,first,tail⟩ := Probe.split_run run
    cases tail
    exact (genesis ok closed limit first (reads.split (Probe.walk first)).1.stable).within
      (List.sublist_append_left _ _)
  | @branch v name id disk _ =>
    rw [← prior] at disk
    exact reading (work := fun w => fork w name id) disk run reads
      (fun _ r _ => branch ok closed limit disk r)
  | @edit v cmd name id disk _ =>
    rw [← prior] at disk
    exact reading (work := fun w => View.patch w name id (fun _ => EditCommand.parse cmd data))
      disk run reads (fun _ r s => patch ok closed limit r s)
  | @merge v name id other guard disk _ =>
    rw [← prior] at disk
    exact reading (work := fun w => View.mergeInto w name id other guard) disk run reads
      (fun _ r s => merge ok closed limit r s)

end Tig.Numbered.Grant
