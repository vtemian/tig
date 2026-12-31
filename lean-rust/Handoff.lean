import Unicode

namespace Tig

-- FileSessions stores both versions of the journal separately. A fresh
-- holder of the directory lock sees the live version, including a rename
-- that has not yet been followed by a successful directory sync.
def Image.files (i : Image) (objects : Probe.Files) : Probe.Files :=
  fun key => if key = "journal" then some (journalBytes i.live) else objects key

private theorem object_ne {key} (valid : hexWord 64 key = true) : key ≠ "journal" := by
  rintro rfl
  contradiction

theorem Image.keeps (i : Image) (l : Probe.Files) : Extends l (i.files l) := by
  intro key data valid present
  simpa [Image.files,object_ne valid] using present

private theorem forget_journal {i : Image} {l p}
    (admit : Admitted (i.files l) p) : Admitted l p := by
  obtain ⟨good,ground,empty,encoding⟩ := admit
  have keep : Extends (i.files l) l := by
    intro key data valid present
    simpa [Image.files,object_ne valid] using present
  have next : Extends (overlay (i.files l) p.batch) (overlay l p.batch) := by
    intro key data valid present
    simpa [overlay,Image.files,object_ne valid] using present
  have fresh : Fresh l p.batch := by
    refine ⟨?_,good.fresh.digest,good.fresh.unique⟩
    intro q mem
    simpa [Image.files,good.fresh.separate q mem] using good.fresh.free q mem
  exact ⟨⟨good.prior,fresh,next.auth good.target,next.tree good.tree,good.name⟩,
    fun q mem => keep.auth (ground q mem),empty,encoding⟩

theorem FileSessions.next_open {base f i durable live}
    (earlier : FileSessions Admitted base f i durable live)
    (initial : Recoverable f base.durable) (visible : Recoverable f base.live) :
    ∃ v, Probe.inspect (i.files live) openView = .ok v ∧ v.log = i.live ∧
      ClosedLog (i.files live) v.log := by
  obtain ⟨_,current,kept⟩ := recoverable_cuts earlier initial visible
  have store := current.grow (kept.trans (i.keeps live))
  obtain ⟨v,eq,disk,_⟩ := store.restart (.refl _) (by simp [Image.files])
  exact ⟨v,open_iff.mpr disk,eq,eq.symm ▸ store.1⟩

-- Use the next writer's actual read trace and possibly interrupted
-- installation. No assumption of admission or a matching prior view.
theorem FileSessions.writer {base f i durable live dir t data p trace} {c : Command}
    (earlier : FileSessions Admitted base f i durable live)
    (initial : Recoverable f base.durable) (visible : Recoverable f base.live)
    (existing : c.create = false)
    (read : Script.Runs ((c.plan data).run dir) trace (.ok (.publish p)))
    (io : Probe.Reads dir (i.files live) trace)
    (limit : BoundedObjects (overlay (i.files live) p.batch))
    (run : Script.Partial (p.install dir) t) :
    p.prior.log = i.live ∧
    ∃ pre rest before tail fd, Step.program p.batch p.bytes = pre ++ rest ∧
      t = before ++ tail ∧ Step.Completed dir 0 pre before fd ∧ Step.Stopped dir fd rest tail ∧
      phases p i (pre.foldl (effect p) i) ∧
      ∀ kept, kept ⊆ p.batch → (crossed pre = true → kept = p.batch) →
        FileSessions Admitted base f (pre.foldl (effect p) i)
          (if crossed pre then overlay live kept else durable) (overlay live kept) := by
  obtain ⟨v,opened,same,healthy⟩ := earlier.next_open initial visible
  obtain ⟨w,built⟩ := Command.produced (Probe.reads_refine _ (names_consistent _) read io)
  have again : Probe.inspect (i.files live) openView = .ok w := by
    cases built with
    | init => contradiction
    | branch disk _ | edit disk _ | merge disk _ => exact open_iff.mpr disk
  have eq := Except.ok.inj (again.symm.trans opened)
  subst w
  obtain ⟨ready,admitted,_⟩ := built.certified healthy limit
  have prior : p.prior.log = i.live := by rw [ready.prior,same]
  have ok := forget_journal admitted
  obtain ⟨pre,rest,before,tail,fd,steps,ops,done,halt⟩ := Step.in_flight run
  have front : pre <+: Step.program p.batch p.bytes := ⟨rest,steps.symm⟩
  refine ⟨prior,pre,rest,before,tail,fd,steps,ops,done,halt,
    classify p i ok.1.fresh.separate front,?_⟩
  intro kept subset synced
  exact .cut earlier prior.symm ok.1.fresh ok front subset synced

end Tig
