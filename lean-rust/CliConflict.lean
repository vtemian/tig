import ConflictCause

namespace Tig.Preflight
open Numbered

variable {c : Command} {args : List String} {path : String} {t out : Trace}
  {answer : Result Bytes} {exit : UInt32}

def Conflict (c : Command) (path : String) (t : Trace) :=
  c.create = false ∧
  ∃ data dir setup replay work closed v front, ∃ (a : Dictionary) (seed : a.Seeded),
    Tx.Attached c path data dir setup ∧
    t = setup ++ (replay ++ work) ++ [(⟨.close,dir,[]⟩,closed)] ∧
    Script.Runs (openView.run dir) replay (.ok v) ∧ Tx.Source c dir replay v front a seed ∧
    Script.Runs (transact dir (Existing.after c data v)) work (.error "conflict") ∧
    Probe.Walk dir work ∧ Cause c a seed dir v work

theorem no_init_conflict (db : Execution .init path t answer)
    (sent : Delivered answer out exit) (special : Special exit) : False := by
  rcases Tx.ran .init db with ⟨_,early⟩ | ⟨data,dir,setup,under,closed,_,attached,call,_⟩
  · rcases early with ⟨bad,_⟩ | ⟨_,_,_,_,_,_,rfl,_,denied⟩
    · contradiction
    · exact special.2 (sent.error.1.trans (access_exit denied.reason))
  · have ⟨_,_,_,_,stdin,_⟩ := attached
    have empty : data = [] := stdin.1
    subst data
    rcases init_stage Dictionary.initial_seeded call sent with
      ⟨_,_,no⟩ | ⟨_,_,_,_,_,_,_,_,_,_,⟨_,_,no,_⟩ | ⟨_,_,_,_,recording⟩⟩
    · exact special.2 no.2.1
    · exact special.2 no.2.1
    · exact special.not_recorded sent recording.1

theorem special_execution (db : Execution c path t answer) (sent : Delivered answer out exit)
    (special : Special exit) :
    Conflict c path t ∧ BranchDecision.Rejected answer out exit "conflict" 3 := by
  have old : c.create = false := by
    cases c with
    | init => exact False.elim (no_init_conflict db sent special)
    | _ => rfl
  rcases returned old db sent with ⟨_,_,_,_,no⟩ | ⟨_,_,_,_,_,_,_,no⟩ |
    ⟨data,dir,setup,ops,closed,attached,rfl,attempt⟩
  · exact False.elim (special.2 no.2.1)
  · exact False.elim (special.2 no.2.1)
  rcases attempt with ⟨_,_,no⟩ | ⟨v,replay,work,front,a,seed,rfl,read,src,call,stage⟩
  · exact False.elim (special.2 no.2.1)
  obtain ⟨walk,no,why⟩ := special_dispatch old call stage sent special
  rw [no.1] at call
  exact ⟨⟨old,data,dir,setup,replay,work,closed,v,front,a,seed,attached,rfl,read,src,call,walk,why⟩,no⟩

theorem cli_conflict (which : route args = some (path,c.words)) (run : Script.Runs (choose args) t exit)
    (special : Special exit) :
    exit = 3 ∧ ∃ before out, t = before ++ out ∧ Conflict c path before ∧
      Delivered (.error "conflict") out 3 := by
  obtain ⟨_,_,_,rfl,db,sent⟩ := Command.finished which run
  obtain ⟨cause,eq,three,_⟩ := special_execution db sent special
  rw [eq,three] at sent
  exact ⟨three,_,_,rfl,cause,sent⟩

end Tig.Preflight
