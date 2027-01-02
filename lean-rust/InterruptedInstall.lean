import EditDecision
import StoredHistory

namespace Tig.Visibility
open Step Renames

variable {dir tmp last : UInt32} {p : Proposal} {t u : Trace}

-- This suffix has no successful rename. A failed rename may be the
-- last request. Closing a temporary descriptor after failure is quiet.
def Quiet (t : Trace) :=
  ∀ x ∈ t, x.1.op = .rename → x.2.errno ≠ 0

theorem Quiet.append (a : Quiet t) (b : Quiet u) : Quiet (t ++ u) := by
  intro x mem
  exact (List.mem_append.mp mem).elim (a x) (b x)

theorem failed {ss} (h : Step.Stopped dir tmp ss t) : Quiet t := by
  rcases h with rfl | ⟨s,_,r,_,rfl,rfl,no,tail⟩
  · simp [Quiet]
  intro x mem
  rcases List.mem_cons.mp mem with rfl | more
  · intro rename ok
    cases s <;> try contradiction
    simp [Step.ok] at no
    exact no ok
  · rcases tail with rfl | ⟨_,_,rfl⟩
    · contradiction
    · obtain rfl := List.mem_singleton.mp more
      intro impossible; contradiction

private def Plain (ss : List Step) := ∀ s ∈ ss, ∀ d f, (s.request d f).op ≠ .rename

private theorem quiet {ss} (h : Completed dir tmp ss t last) (plain : Plain ss) : Quiet t := by
  induction h with
  | nil => simp [Quiet]
  | cons _ _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | more
    · exact fun eq => False.elim (plain _ (.head _) _ _ eq)
    · exact ih (fun s inside => plain s (.tail _ inside)) x more

private theorem before {α} {pre ss : List α} {x s rest}
    (cut : ss ++ [x] = pre ++ s::rest) : pre <+: ss := by
  rcases List.append_eq_append_iff.mp cut with ⟨mid,rfl,eq⟩ | ⟨mid,h,_⟩
  · cases mid with
    | nil => simp
    | cons =>
      have := congrArg List.length eq
      simp at this
  · exact ⟨mid,h.symm⟩

private def staging (data : Bytes) : List Step :=
  [.cleanup,.create,.write (pack data),.flush,.close]

private theorem clean (bytes) : Plain (staging bytes) := by
  intro s mem
  simp [staging] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp [request]

-- Select the last completely installed object by the script position
-- alone, before choosing a file image or assuming any digest is valid.
private theorem split_files {xs : Batch} {pre endSteps : List Step}
    (silent : Plain endSteps) (front : pre <+: replacements xs ++ endSteps) :
    ∃ kept tail, kept <+: xs ∧ pre = replacements kept ++ tail ∧ Plain tail := by
  induction xs generalizing pre with
  | nil =>
    change pre <+: endSteps at front
    exact ⟨[],pre,List.nil_prefix,rfl,fun s h => silent s (front.subset h)⟩
  | cons p xs ih =>
    let one := replace p.1 p.2
    change pre <+: (one ++ replacements xs) ++ endSteps at front
    rw [List.append_assoc] at front
    rcases List.prefix_or_prefix_of_prefix front (List.prefix_append _ _) with small | more
    · obtain ⟨rest,eq⟩ := small
      cases rest with
      | nil =>
        rw [List.append_nil] at eq
        exact ⟨[p],[],List.prefix_append [p] xs,
          by rw [eq]; simp [replacements,one],by simp [Plain]⟩
      | cons s ss =>
        have sub := before (ss := staging p.2) (x := Step.rename p.1) eq.symm
        exact ⟨[],pre,List.nil_prefix,rfl,fun s h => clean p.2 s (sub.subset h)⟩
    · obtain ⟨rest,eq⟩ := more
      obtain ⟨suffix,a⟩ := front
      rw [← eq,List.append_assoc] at a
      obtain ⟨kept,tail,sub,split,plain⟩ := ih (pre := rest) ⟨suffix,List.append_cancel_left a⟩
      refine ⟨p::kept,tail,List.prefix_cons_iff.mpr (.inr ⟨_,rfl,sub⟩),?_,plain⟩
      rw [← eq,split]
      exact (List.append_assoc one (replacements kept) tail).symm

def Segment (p : Proposal) (dir : UInt32) (kept : Batch) (ops suffix : Trace) (fd : UInt32) :=
  kept <+: ordered p.batch ∧ Completed dir 0 (replacements kept) ops fd ∧ Quiet suffix ∧
  ∃ pre s rest mid tail final,
    visibleSteps p = replacements kept ++ (pre ++ s::rest) ∧
    suffix = mid ++ tail ∧ Completed dir fd pre mid final ∧
    Step.Stopped dir final (s::rest) tail

def Stopped (p : Proposal) (dir : UInt32) (t : Trace) :=
  ∃ kept ops suffix fd, t = ops ++ suffix ∧ Segment p dir kept ops suffix fd

theorem stopped {pre s rest tail fd} (front : visibleSteps p = pre ++ s::rest)
    (done : Completed dir 0 pre t fd) (no : Step.Stopped dir fd (s::rest) tail) :
    Stopped p dir (t ++ tail) := by
  let first := Step.barrier "object directory sync failed"
  let extra := first :: staging p.bytes
  have plain : Plain extra := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | more
    · simp [first,request]
    · exact clean _ x more
  have eq : (replacements (ordered p.batch) ++ extra) ++ [.rename "journal"] = visibleSteps p := by
    simp [visibleSteps,objectSteps,extra,first,staging,replace,replacements,ordered,List.append_assoc]
  obtain ⟨kept,_,sub,rfl,ok⟩ := split_files plain (before (eq.trans front))
  obtain ⟨ops,_,mid,rfl,files,more⟩ := cut done
  exact ⟨kept,ops,_,mid,List.append_assoc _ _ _,sub,files,(quiet more ok).append (failed no),
    _,s,rest,_,tail,fd,front.trans (List.append_assoc _ _ _),rfl,more,no⟩

def Exposed (p : Proposal) (dir : UInt32) (t : Trace) :=
  (∃ fd, Completed dir 0 (visibleSteps p) t fd) ∨ ∃ r, Recording.FinalSync p dir t r

theorem interrupted (run : Script.Partial (p.install dir) t) :
    Stopped p dir t ∨ Exposed p dir t := by
  obtain ⟨pre,rest,before,tail,fd,steps,rfl,done,halt⟩ := Step.in_flight run
  cases rest with
  | nil =>
    rw [List.append_nil] at steps
    subst pre
    have empty : tail = [] := by simpa [Step.Stopped] using halt
    rw [empty,List.append_nil]
    obtain ⟨r,last,_⟩ := Recording.complete done
    exact .inr (.inr ⟨r,last⟩)
  | cons s ss =>
    rcases Recording.boundary steps with ⟨more,front⟩ | ⟨rfl,rfl,rfl⟩
    · have cut : Step.Stopped dir fd (s::more) tail := by
        rcases halt with rfl | ⟨_,_,_,_,eq,rfl,bad,tail⟩
        · exact .inl rfl
        · cases eq; exact .inr ⟨_,_,_,_,rfl,rfl,bad,tail⟩
      exact .inl (stopped front done cut)
    rcases halt with rfl | ⟨_,_,r,_,eq,rfl,_,tail⟩
    · rw [List.append_nil]; exact .inr (.inl ⟨fd,done⟩)
    · cases eq
      have empty := tail.resolve_right (by simp [Recording.barrier,ownsTemp])
      rw [empty]
      exact .inr (.inr ⟨r,before,fd,done,rfl⟩)

theorem attempt {v pending row g out answer} (guard : g ≠ some "")
    (run : Script.Runs ((prepare v pending row g).run dir) t out)
    (last : Script.Runs (finish dir (out.map Plan.publish)) u answer) :
    (∃ e, answer = .error e ∧ Probe.Walk dir (t ++ u) ∧ u = [] ∧
      Numbered.Publication.Refused dir v pending row g t e) ∨
    ∃ p, Numbered.Publication.Approved dir v pending row g t p ∧
      Recording.Outcome p dir u answer := by
  rcases Numbered.Publication.returned guard run last with ⟨e,_,bad,rfl,eq,_⟩ | ⟨p,_,yes,trace⟩
  · rw [List.append_nil]; exact .inl ⟨e,eq,Probe.walk run,rfl,bad⟩
  · exact .inr ⟨p,yes,trace⟩

-- The host assumptions apply at individual successful replacements.
-- No restriction is imposed on the image during scratch-file writes.
inductive Honors (disk : Trace → Probe.Files) (dir : UInt32) : Trace → Batch → Trace → Prop where
  | start (pre) : Honors disk dir pre [] []
  | next {pre key data ops fd xs rest} : Replacement.Installed dir key data ops fd →
      (∀ q, disk (pre ++ ops) q = if q = key then some data else disk pre q) →
      Honors disk dir (pre ++ ops) xs rest →
      Honors disk dir pre ((key,data)::xs) (ops ++ rest)

theorem Honors.exact_image {disk pre xs} (h : Honors disk dir pre xs t)
    (unique : (xs.map Prod.fst).Nodup) : disk (pre ++ t) = overlay (disk pre) xs := by
  induction h with
  | start => funext q; rw [List.append_nil]; rfl
  | @next pre key data ops fd xs rest _ replace _ ih =>
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp unique
    rw [← List.append_assoc,ih tail]
    funext q
    by_cases same : q = key
    · subst q
      have empty : xs.lookup key = none := by
        cases eq : xs.lookup key with
        | none => rfl
        | some v => exact False.elim (unused (List.mem_map.mpr ⟨(key,v),lookup_member eq,rfl⟩))
      simp [overlay,replace,empty,List.lookup]
    · simp [overlay,replace,List.lookup,same,beq_eq_false_iff_ne.mpr same]

theorem unchanged {start initial bytes kept ops suffix fd}
    (cut : Segment p dir kept ops suffix fd) (disk : Trace → Probe.Files) (pre : Trace)
    (fresh : Fresh (disk pre) p.batch) (host : Honors disk dir pre kept ops)
    (quiet : Extends (disk (pre ++ ops)) (disk (pre ++ ops ++ suffix)))
    (prior : Continuity.History start initial bytes (disk pre)) :
    Continuity.History start initial bytes (disk (pre ++ ops ++ suffix)) := by
  have perm : (ordered p.batch).Perm p.batch := List.mergeSort_perm _ _
  have unique := (perm.symm.map Prod.fst).nodup fresh.unique
  have written := host.exact_image (unique.sublist (cut.1.sublist.map Prod.fst))
  have sub : kept ⊆ p.batch := fun _ h => perm.mem_iff.mp (cut.1.subset h)
  exact (prior.unchanged (by rw [written]; exact fresh.preserves sub)).unchanged quiet

end Tig.Visibility
