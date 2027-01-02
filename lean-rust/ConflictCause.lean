import CliPreflight

namespace Tig.Preflight
open Numbered

variable {dir : UInt32} {v : View} {c : Command} {data : Bytes} {answer : Result Bytes}
  {out work : Trace} {exit : UInt32} {a : Dictionary} {seed : a.Seeded} {p : Proposal}

def Special (exit : UInt32) := exit ≠ 0 ∧ exit ≠ 1

theorem Special.error (h : Special exit) (sent : Delivered answer out exit) :
    ∃ e, answer = .error e ∧ Tig.status e ≠ 1 := by
  cases sent with
  | success => unfold Special at h; split at h <;> simp at h
  | diagnostic => exact ⟨_,rfl,h.2⟩

theorem recording_ordinary (outcome : Recording.Outcome p dir work answer) : Ordinary answer := by
  intro e error
  rcases outcome with ⟨_,eq,stopped⟩ | ⟨r,_,final⟩
  · cases error.symm.trans eq
    obtain ⟨_,s,_,_,_,_,_,steps,_,_,_,_,rfl⟩ := stopped
    apply Step.ordinary p.batch p.bytes
    change s ∈ visibleSteps p ++ [Recording.barrier]
    rw [steps]; simp
  · rw [final,Recording.report] at error
    split at error
    · contradiction
    · cases error; rfl

theorem Special.not_recorded (h : Special exit) (sent : Delivered answer out exit)
    (done : Recording.Outcome p dir work answer) : False := by
  obtain ⟨e,eq,bad⟩ := h.error sent
  exact bad (recording_ordinary done e eq)

def Stale (v : View) (name id : String) (work : Trace) :=
  work = [] ∧ hexWord 64 id = true ∧
  WireIndex.lastID (utf8 name) [] (MergeDecision.events v) ≠ utf8 id

def Cause (c : Command) (a : Dictionary) (seed : a.Seeded) (dir : UInt32)
    (v : View) (work : Trace) :=
  match c with
  | .branch name id => validRef name = true ∧ Existing.latest v name ≠ [] ∧
      BranchDecision.Reviewed dir v name id work 2
  | .edit _ name id => Stale v name id work
  | .merge name id other g => Stale v name id work ∨
      (PatchDecision.Passed v name id ∧ MergeCause a seed dir v id other g work)
  | _ => False

theorem Special.changed {name id} (h : Special exit)
    (decision : Decision name id (v.rows.map Prod.fst) work answer out exit) :
    PatchDecision.Passed v name id ∨
    (Stale v name id work ∧ BranchDecision.Rejected answer out exit "conflict" 3) := by
  rcases decision with ⟨hex,tip⟩ | ⟨empty,⟨_,bad⟩ | ⟨hex,ne,bad⟩⟩
  · exact .inl (checked hex tip)
  · exact False.elim (h.2 bad.2.1)
  · exact .inr ⟨⟨empty,hex,ne⟩,bad⟩

-- This excludes usage errors for recognized forms as well as ruling
-- out a conflict from any of the read commands, even on faulty storage.
theorem special_dispatch (old : c.create = false)
    (call : Script.Runs (transact dir (Existing.after c data v)) work answer)
    (stage : Checks c data a seed dir v work answer out exit)
    (sent : Delivered answer out exit) (h : Special exit) :
    Probe.Walk dir work ∧ BranchDecision.Rejected answer out exit "conflict" 3 ∧
      Cause c a seed dir v work := by
  obtain ⟨e,rfl,bad⟩ := h.error sent
  cases c with
  | init => contradiction
  | head name =>
    simp only [Existing.after,View.current] at call
    split at call <;> cases call
    exact False.elim (bad rfl)
  | log name =>
    rw [Existing.after,View.history,View.current] at call
    split at call <;> cases call
    exact False.elim (bad rfl)
  | recover => exact False.elim (h.2 (stage.1 e rfl).2.2.1)
  | cat id q =>
    have ran := Power.queried (plan := v.cat id q) call
    exact False.elim (bad (TraceFailure.lookup (Lookup.cat ran)).2)
  | list id =>
    have ran := Power.queried (plan := do return jsonObject (← v.entries id)) call
    rcases Probe.split_any ran with ⟨_,eq,err⟩ | ⟨_,_,_,_,_,done⟩
    · cases eq
      exact False.elim (bad (Listing.ordinary (Listing.failed err)).2)
    · cases done
  | branch name id =>
    rcases stage with ⟨_,_,no⟩ | ⟨valid,⟨walk,_,⟨_,_,no,_⟩ | ⟨busy,test,no⟩ | ⟨_,_,_,no⟩⟩ |
      ⟨_,_,_,_,_,_,_,_,done⟩⟩
    · exact False.elim (h.2 no.2.1)
    · exact False.elim (h.2 no.2.1)
    · exact ⟨walk,no,valid,busy,test⟩
    · exact False.elim (h.2 no.2.1)
    · exact False.elim (h.not_recorded sent done)
  | edit op name id =>
    rcases h.changed (v := v) stage.1 with pass | ⟨stale,no⟩
    · rcases stage.2 pass with ⟨_,no,_⟩ | ⟨_,_,_,_,_,done⟩
      · exact False.elim (h.2 no.2.1)
      · exact False.elim (h.not_recorded sent done.1)
    · exact ⟨stale.1.symm ▸ Probe.Walk.still,no,stale⟩
  | merge name id other g =>
    rcases h.changed (v := v) stage.1 with pass | ⟨stale,no⟩
    · rcases stage.2 pass with ⟨walk,⟨_,no,_⟩ | ⟨no,why⟩⟩ | ⟨_,_,_,_,_,done⟩
      · exact False.elim (h.2 no.2.1)
      · exact ⟨walk,no,.inr ⟨pass,why⟩⟩
      · exact False.elim (h.not_recorded sent done.1)
    · exact ⟨stale.1.symm ▸ Probe.Walk.still,no,.inl stale⟩

end Tig.Preflight
