import Access
import Calls

namespace Tig

-- Reach the actual continuation of a bind after the last reply to its
-- first script. No reply from the continuation is needed.
theorem Script.At.continueWith {α β} {p : Script α} {w t a u}
    (seen : At p w t (.done a) u) (k : α → Script β) :
    At (p >>= k) w t (k a) u := by
  generalize eq : Script.done a = rest at seen
  induction seen with
  | here => subst_vars; exact .here _ _
  | next ret _ ih => exact .next ret (ih eq)

namespace DirectoryInput

-- The host constructs a CString from the bytes passed by repository.
def located (path : String) : Option Bytes :=
  let raw := utf8 path
  if raw.length ≥ 4096 || raw.contains 0 then none else some (raw ++ [0])

theorem locate (path : String) (create : Bool) (plan : Unit → Probe Plan) :
    match located path with
    | none => ¬ directoryPath path ∧
        repository path create plan = .done (.error "invalid repository path")
    | some name => directoryPath path ∧ name.length ≤ 4096 ∧
        name = utf8 path ++ [0] ∧ (0 : UInt8) ∉ name.dropLast ∧
        ∃ k, repository path create plan = .ask
          (if create then ⟨.mkdir,0,utf8 path⟩ else ⟨.directory,0xffffffff,utf8 path⟩) k := by
  by_cases bad : ((utf8 path).length ≥ 4096 || (utf8 path).contains 0) = true
  · simp only [located,repository,bad,↓reduceIte]
    exact ⟨by simp [directoryPath] at *; grind,rfl⟩
  · simp only [located,repository,if_neg bad]
    have ok : directoryPath path := by simpa [directoryPath] using bad
    refine ⟨ok,by simpa using Nat.succ_le_of_lt ok.1,trivial,by simpa using ok.2,?_⟩
    cases create <;> exact ⟨_,rfl⟩

-- Upon a failed parent sync the next operation closes the repository
-- descriptor even if that close blocks forever. Its reply is discarded.
theorem closing {dir w u v sync} {lock : Reply} (plan : Unit → Probe Plan)
    (acquired : Script.single ⟨.lock,dir,[]⟩ w = .ok lock u) (ok : lock.errno = 0)
    (failed : Script.At (syncParent dir) u sync (.done false) v) :
    Script.At (withDirectory dir true plan) w ((⟨.lock,dir,[]⟩,lock)::sync)
      (.ask ⟨.close,dir,[]⟩ (fun _ => .done (.error "parent directory sync failed"))) v := by
  have lockedRun : Script.At (locked dir true plan) w ((⟨.lock,dir,[]⟩,lock)::sync)
      (.done (.error "parent directory sync failed")) v := by
    refine .next acquired ?_
    simp only [Script.thenDo,ok,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    exact failed.continueWith (fun synced => if !synced then
      pure (.error "parent directory sync failed") else transact dir (plan ()))
  exact lockedRun.continueWith (fun answer => do
    let _ ← Script.call .close dir
    return answer)

end DirectoryInput
end Tig
