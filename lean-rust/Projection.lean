import References
import Restart

namespace Tig

-- An independent per-ref state machine. It sees neither the global log
-- nor the snapshot metadata. The outer none denotes a broken CAS chain,
-- the inner none an absent name. Entries are stored newest first.
abbrev Transition := Option String × String

def project (name : String) : Journal → List Transition
  | [] => []
  | e :: older =>
    if e.name = name then (e.expected, e.next) :: project name older
    else project name older

def replayRef : List Transition → Option (Option String)
  | [] => some none
  | (expected, next) :: older => do
    let current ← replayRef older
    if current = expected then some (some next) else none

theorem refinement {j : Journal} (ok : replay j = true) (name : String) :
    replayRef (project name j) = some (head name j) := by
  induction j with
  | nil => rfl
  | cons e past ih =>
    rw [replay,Bool.and_eq_true] at ok
    have cas : head e.name past = e.expected :=
      eq_of_beq ((authorized ..).mp (eq_of_beq ok.2 : check past e none = .accept)).1
    by_cases same : e.name = name
    · subst name
      simp [project,replayRef,ih ok.1,cas,head]
    · simp [project,head,same,ih ok.1]

theorem replay_checked (v : View) (name : String) :
    replayRef (project name v.log) = some (v.refs.lookup name) := by
  rw [refs_latest]
  exact refinement v.checked name

-- The same freshly reopened disk supplies both the per-name replay
-- result and the first-parent chain of the acknowledged writer.
theorem post_crash {p : Proposal} {dir t reply start f i d l g}
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply))
    (ok : Admitted f p) (old : ClosedLog f p.prior.log)
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) :
    reply = idLine p.row.next ∧ ∃ v : View,
      v.log = i.crash survives ∧ OnDisk g v ∧
      Probe.inspect g recoverPlan = .ok (.answer (jsonObject v.refs)) ∧
      (∀ name, replayRef (project name v.log) = some (v.refs.lookup name)) ∧
      p.event ∈ v.log ∧ ∃ tip, v.refs.lookup p.row.name = some tip ∧
        Chain v.log p.row.next tip := by
  have sep := ok.1.fresh.separate
  obtain ⟨out,mem,tip,recovered,path⟩ := no_lost_receipt ack sep later.projects.1 survives
  obtain ⟨_,_,_,synced⟩ := acknowledged_image sep ack start
  have image := ok.installs old
  obtain ⟨v,chosen,disk,scan⟩ := restart_recovery later (by rw [synced]; exact image)
    (by rw [synced]; exact image) survives saved file
  rw [← chosen] at mem recovered path
  refine ⟨out,v,chosen,disk,scan,replay_checked v,mem,tip,?_,path⟩
  rw [refs_latest]
  unfold recover at recovered
  split at recovered
  · exact Option.some.inj recovered
  · contradiction

end Tig
