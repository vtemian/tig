import WireHistory
import Renames

namespace Tig.Continuity

def Closed (f : Probe.Files) (rs : List Row) :=
  ∀ r ∈ rs, TreeBacked f r.next

theorem closed_iff (v : View) (f : Probe.Files) :
    Closed f (v.rows.map Prod.fst) ↔ ClosedLog f v.log := by
  simp only [Closed,ClosedLog,View.log,events,List.forall_mem_map,List.mem_reverse]
  rfl

theorem Closed.grow {f g rs} (h : Closed f rs) (more : Extends f g) : Closed g rs :=
  fun r m => more.tree (h r m)

structure Installed (f g : Probe.Files) (p : Proposal) : Prop where
  extendsFiles : Extends f g
  stored : g p.row.next = some (snapshot p.target)
  preserves : Closed f (p.prior.rows.map Prod.fst) →
    Closed g (p.prior.rows.map Prod.fst ++ [p.row])

theorem connect {p : Proposal} {f g}
    (keep : Extends f g) (object : g p.row.next = some (snapshot p.target))
    (preserve : ClosedLog f p.prior.log → ClosedLog g (installed p)) :
    Installed f g p := by
  refine ⟨keep,object,fun before => ?_⟩
  have after := preserve ((closed_iff _ _).mp before)
  rw [← p.nextLog,← closed_iff] at after
  simpa [Proposal.nextView] using after

theorem placed {f p} (ok : Admitted f p) : Installed f (overlay f p.batch) p :=
  connect (ok.1.fresh.preserves (List.Subset.refl _)) ok.1.target.1 ok.1.closed

theorem renamed {f p dir tmp t fd} (ok : Admitted f p)
    (done : Step.Completed dir tmp (objectSteps p.batch) t fd) :
    Installed f (Renames.image f t) p := by
  rw [(Renames.installed_objects ok.1.fresh done).1]
  exact placed ok

-- Explicitly allow orphan objects and visible renames without receipts.
-- Neither of these events can overwrite a previously retained object.
inductive History (start : Bytes) (initial : Probe.Files) : Bytes → Probe.Files → Prop where
  | stop : History start initial start initial
  | unchanged {bytes f g} : History start initial bytes f → Extends f g → History start initial bytes g
  | publish {old p f g} : History start initial old f →
      readLog old = .ok (p.prior.rows.map Prod.fst) → Wire.Update p → Installed f g p →
      History start initial p.bytes g

theorem projected {start initial bytes f} (h : History start initial bytes f) :
    Wire.Trace start bytes ∧ Extends initial f := by
  induction h with
  | stop => exact ⟨.stop,.refl _⟩
  | unchanged _ grow ih => exact ⟨ih.1,ih.2.trans grow⟩
  | publish _ read step files ih => exact ⟨.publish ih.1 read step,ih.2.trans files.extendsFiles⟩

def Along (f : Probe.Files) (bytes : Bytes) (name receipt : String) :=
  ∀ rs, readLog bytes = .ok rs → Closed f rs ∧
    ∃ last, Wire.tip name rs.reverse = some last ∧ Path f receipt last

theorem Along.grow {f g bytes name receipt} (h : Along f bytes name receipt) (more : Extends f g) :
    Along g bytes name receipt := by
  intro rs read
  obtain ⟨closed,last,eq,path⟩ := h rs read
  exact ⟨closed.grow more,last,eq,path.grow more⟩

theorem Along.publish {f g bytes name receipt p} (h : Along f bytes name receipt)
    (read : readLog bytes = .ok (p.prior.rows.map Prod.fst))
    (step : Wire.Update p) (files : Installed f g p) : Along g p.bytes name receipt := by
  intro rs loaded
  cases Except.ok.inj (loaded.symm.trans step.2.2.1)
  obtain ⟨closed,last,headOK,path⟩ := h _ read
  refine ⟨files.preserves closed,?_⟩
  have kept := path.grow files.extendsFiles
  rw [List.reverse_append]
  change ∃ last, Wire.tip name (p.row :: (p.prior.rows.map Prod.fst).reverse) = some last ∧ _
  rw [Wire.tip]
  split
  · next same =>
    have prior : head p.event.name p.prior.log = some last := by
      rw [Wire.head_exact,← eq_of_beq same] at headOK
      exact headOK
    have first := parent p.allowed prior
    change (if p.target.first.isEmpty then none else some p.target.first) = some last at first
    split at first
    · contradiction
    exact ⟨_,rfl,.child kept ⟨files.stored,step.1,step.2.1⟩ (Option.some.inj first)⟩
  · exact ⟨_,headOK,kept⟩

theorem Along.keep {f g start bytes name receipt} (h : Along f start name receipt)
    (later : History start f bytes g) : Along g bytes name receipt := by
  induction later with
  | stop => exact h
  | unchanged _ more ih => exact ih.grow more
  | publish _ read step files ih => exact ih.publish read step files

def Survived (initial final : Probe.Files) (bytes : Bytes) (past : List Row) (name receipt : String) :=
  Extends initial final ∧ Wire.Kept past name receipt bytes ∧ Along final bytes name receipt

theorem survived {p old initial final bytes} (step : Wire.Update p)
    (files : Installed old initial p) (prior : Closed old (p.prior.rows.map Prod.fst))
    (later : History p.bytes initial bytes final) :
    Survived initial final bytes (p.prior.rows.map Prod.fst ++ [p.row]) p.row.name p.row.next := by
  obtain ⟨future,keep⟩ := projected later
  refine ⟨keep,Wire.survived step future,Along.keep ?_ later⟩
  intro rs read
  cases Except.ok.inj (read.symm.trans step.2.2.1)
  have closed := files.preserves prior
  exact ⟨closed,p.row.next,by simp [Wire.tip],.origin (closed p.row (by simp))⟩

theorem reloaded {initial final bytes past name receipt rs}
    (h : Survived initial final bytes past name receipt) (read : readLog bytes = .ok rs) :
    ∃ more, rs = past ++ more ∧ Closed final rs ∧
      ∃ last, Wire.tip name rs.reverse = some last ∧ Path final receipt last := by
  obtain ⟨more,eq,_⟩ := Wire.reloaded h.2.1 read
  exact ⟨more,eq,h.2.2 rs read⟩

end Tig.Continuity
