import Parents

namespace Tig

-- A process can stop between any two replies, without returning a result.
-- In particular, this definition does not require extending the execution
-- to an acknowledged write or assuming success of the next syscall.
inductive Script.Partial {α} : Script α → Trace → Prop where
  | stop (p) : Partial p []
  | next {q k r t} : Partial (k r) t → Partial (.ask q k) ((q,r)::t)

theorem Script.Runs.front {α} {p : Script α} {t result} (run : Script.Runs p t result)
    {before} (pre : before <+: t) : Script.Partial p before := by
  induction run generalizing before with
  | done =>
    have eq := List.prefix_nil.mp pre
    exact eq.symm ▸ Script.Partial.stop _
  | ask _ ih =>
    rcases List.prefix_cons_iff.mp pre with rfl | ⟨_,rfl,h⟩
    · exact .stop _
    · exact .next (ih h)

-- The only optional reply after a failed request is closing an owned FD.
def Step.Stopped (dir fd : UInt32) (rest : List Step) (tail : Trace) : Prop :=
  tail = [] ∨ ∃ s ss r suffix, rest = s :: ss ∧ tail = (s.request dir fd,r)::suffix ∧
    s.ok r = false ∧ (suffix = [] ∨ s.ownsTemp = true ∧ ∃ reply, suffix = [(⟨.close,fd,[]⟩,reply)])

private theorem aborted {s : Step} {fd t} (run : Script.Partial (s.abort fd) t) :
    t = [] ∨ s.ownsTemp = true ∧ ∃ reply, t = [(⟨.close,fd,[]⟩,reply)] := by
  unfold Step.abort at run
  split at run
  · next owns =>
    cases run with
    | stop => exact .inl rfl
    | next h => cases h; exact .inr ⟨owns,_,rfl⟩
  · cases run; exact .inl rfl

-- Read the effective prefix from an actual execution, including the
-- failed exchange and optional cleanup. No additional effects are hidden.
theorem Step.in_flight {dir tmp ss t}
    (run : Script.Partial (Step.play dir tmp ss) t) :
    ∃ pre rest before tail fd, ss = pre ++ rest ∧ t = before ++ tail ∧
      Step.Completed dir tmp pre before fd ∧ Step.Stopped dir fd rest tail := by
  induction ss generalizing tmp t with
  | nil =>
    rw [play] at run
    cases run
    exact ⟨[],[],[],[],tmp,rfl,rfl,.nil _,.inl rfl⟩
  | cons s more ih =>
    rw [play] at run
    cases run with
    | stop => exact ⟨[],_,[],[],tmp,rfl,rfl,.nil _,.inl rfl⟩
    | @next _ _ r t h =>
      dsimp only at h
      split at h
      · next good =>
        obtain ⟨pre,rest,before,tail,fd,steps,trace,done,halt⟩ := ih h
        exact ⟨s::pre,rest,(s.request dir tmp,r)::before,tail,fd,
          by rw [steps]; rfl,by rw [trace]; rfl,.cons good done,halt⟩
      · next bad =>
        exact ⟨[],_,[],_,tmp,rfl,rfl,.nil _,.inr ⟨s,more,r,t,rfl,rfl,
          Bool.eq_false_iff.mpr bad,aborted h⟩⟩

-- Extend a modeled history by this trace, deriving its admission from
-- the same Ready certificate as a returning writer. Prior sessions may
-- include a visible but not yet durable journal.
theorem Ready.in_flight {base f i durable live v p dir t}
    (earlier : FileSessions Admitted base f i durable live)
    (current : i.live = View.log v)
    (ready : Ready live v p) (fits : ShortStrings)
    (source : v = .blank ∨ Probe.inspect live openView = .ok v)
    (old : ClosedLog live v.log) (run : Script.Partial (p.install dir) t) :
    ∃ pre rest before tail fd, Step.program p.batch p.bytes = pre ++ rest ∧
      t = before ++ tail ∧ Step.Completed dir 0 pre before fd ∧ Step.Stopped dir fd rest tail ∧
      phases p i (pre.foldl (effect p) i) ∧
      ∀ kept, kept ⊆ p.batch → (crossed pre = true → kept = p.batch) →
        FileSessions Admitted base f (pre.foldl (effect p) i)
          (if crossed pre then overlay live kept else durable) (overlay live kept) := by
  obtain ⟨pre,rest,before,tail,fd,steps,trace,done,halt⟩ := Step.in_flight run
  have front : pre <+: Step.program p.batch p.bytes := ⟨rest,steps.symm⟩
  refine ⟨pre,rest,before,tail,fd,steps,trace,done,halt,
    classify p i ready.fresh.separate front,?_⟩
  intro kept sub synced
  exact .cut earlier (by rw [ready.prior]; exact current) ready.fresh
    (ready.admitted fits source old) front sub synced

def visibleSteps (p : Proposal) :=
  (objectSteps p.batch ++ [.barrier "object directory sync failed"]) ++
    Step.replace "journal" p.bytes

theorem visible_image (p : Proposal) (i : Image) (sep : Separate p.batch) :
    (visibleSteps p).foldl (effect p) i = ⟨i.live,installed p⟩ ∧ crossed (visibleSteps p) = true := by
  constructor
  · rw [visibleSteps,List.foldl_append,List.foldl_append,unchanged (objects_only sep)]
    simp [effect,installed,Step.replace]
  · simp [visibleSteps,crossed]

private theorem ordinary_step {p s} (mem : s ∈ visibleSteps p) :
    Step.reason s ≠ "uncertain commit, inspect history" := by
  simp only [visibleSteps,objectSteps,List.mem_append,List.mem_flatMap,Step.replace,
    List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (⟨_,_,h⟩ | h) | h
  all_goals repeat' first | subst s; simp [Step.reason] | rcases h with h | h

private theorem last_failure {p : Proposal} {pre s rest}
    (steps : Step.program p.batch p.bytes = pre ++ s :: rest)
    (why : "uncertain commit, inspect history" = Step.reason s) :
    pre = visibleSteps p ∧ s = .barrier "uncertain commit, inspect history" ∧ rest = [] := by
  change visibleSteps p ++ [.barrier "uncertain commit, inspect history"] = _ at steps
  rcases List.append_eq_append_iff.mp steps with ⟨mid,rfl,eq⟩ | ⟨mid,h,eq⟩
  · cases mid with
    | nil => simp_all
    | cons x xs =>
      have := congrArg List.length eq
      simp at this
  · cases mid with
    | nil =>
      rw [List.append_nil] at h
      exact ⟨h.symm,(List.cons.inj eq).1,(List.cons.inj eq).2⟩
    | cons x xs =>
      have same : s = x := (List.cons.inj eq).1
      exact False.elim (ordinary_step (p := p) (by simp [h,same]) why.symm)

-- Pin the exact cut at the first uncertain failure. The new journal is
-- visible and its entire object set has already crossed the first barrier.
theorem uncertain_visible {p : Proposal} {dir t} (sep : Separate p.batch)
    (fail : Script.Runs (p.install dir) t (.error "uncertain commit, inspect history")) (i : Image) :
    ∃ before fd r, t = before ++ [(⟨.sync,dir,[]⟩,r)] ∧ Reply.errno r ≠ 0 ∧
      Step.Completed dir 0 (visibleSteps p) before fd ∧
      (visibleSteps p).foldl (effect p) i = ⟨i.live,installed p⟩ ∧ crossed (visibleSteps p) = true := by
  obtain ⟨pre,s,rest,before,fd,r,tail,steps,done,trace,bad,abort,why⟩ := Step.interrupted fail
  obtain ⟨rfl,rfl,rfl⟩ := last_failure (p := p) steps why
  simp [Step.abort,Step.ownsTemp] at abort
  cases abort
  exact ⟨before,fd,r,trace,by simpa [Step.ok] using bad,done,visible_image p i sep⟩

end Tig
