import Ledger

namespace Tig

inductive Plan where
  | answer (bytes : Bytes)
  | publish (proposal : Proposal)

def finish (dir : UInt32) : Result Plan → Script (Result Bytes)
  | .error e => .done (.error e)
  | .ok (.answer bs) => .done (.ok bs)
  | .ok (.publish p) => do
    match ← p.install dir with
    | .error e => return .error e
    | .ok () => return .ok (idLine p.row.next)

def transact (dir : UInt32) (plan : Probe Plan) := plan.run dir >>= finish dir

theorem Step.noConflict (batch : Batch) (bytes : Bytes) (s : Step)
    (h : s ∈ Step.program batch bytes) : s.reason ≠ "conflict" := by
  simp only [program,List.mem_append,List.mem_flatMap,replace,List.mem_cons,List.not_mem_nil,
             or_false] at h
  rcases h with ((⟨_,_,h⟩ | h) | h) | h
  all_goals repeat' first | subst s; simp [reason] | rcases h with h | h

theorem post_plan {dir p t e}
    (h : Script.Runs (finish dir (.ok (.publish p))) t (.error e)) :
    e ≠ "conflict" := by
  simp only [finish] at h
  obtain ⟨x,_,_,_,disk,tail⟩ := Script.bind_runs _ _ h
  cases x with
  | ok => cases tail
  | error msg =>
    cases tail
    obtain ⟨pre,s,rest,_,_,_,_,eq,_,_,_,_,reason⟩ := Step.interrupted disk
    rw [reason]
    exact Step.noConflict _ _ s (by rw [eq]; simp)

theorem no_install {dir plan t}
    (h : Script.Runs (transact dir plan) t (.error "conflict")) : Probe.ReadOnly t := by
  obtain ⟨x,a,b,eq,probe,tail⟩ := Script.bind_runs _ _ h
  cases x with
  | error => cases tail; simp [eq]; exact Probe.readonly dir plan probe
  | ok answer =>
    cases answer with
    | answer => cases tail
    | publish => exact False.elim (post_plan tail rfl)

theorem receipt_trace {dir p t bytes}
    (h : Script.Runs (finish dir (.ok (.publish p))) t (.ok bytes)) :
    bytes = idLine p.row.next ∧ ∃ fd, Step.Completed dir 0 (Step.program p.batch p.bytes) t fd := by
  simp only [finish] at h
  obtain ⟨x,a,b,eq,disk,tail⟩ := Script.bind_runs _ _ h
  cases x with
  | error => cases tail
  | ok =>
    cases tail
    simp only [List.append_nil] at eq
    exact ⟨rfl,eq.symm ▸ Step.acknowledged disk⟩

def syncParent (dir : UInt32) : Script Bool := do
  let parent ← Script.call .directory dir (utf8 "..")
  if parent.errno != 0 then return false
  let synced ← Script.call .sync parent.value
  let closed ← Script.call .close parent.value
  return synced.errno == 0 && closed.errno == 0

def locked (dir : UInt32) (create : Bool) (plan : Unit → Probe Plan) :
    Script (Result Bytes) := do
  let lock ← Script.call .lock dir
  if lock.errno != 0 then return .error "cannot acquire repository lock"
  if create then
    if !(← syncParent dir) then return .error "parent directory sync failed"
  transact dir (plan ())

def withDirectory (dir : UInt32) (create : Bool) (plan : Unit → Probe Plan) :
    Script (Result Bytes) := do
  let answer ← locked dir create plan
  let _ ← Script.call .close dir
  return answer

theorem released {dir create plan t result}
    (run : Script.Runs (withDirectory dir create plan) t result) :
    ∃ before r, Script.Runs (locked dir create plan) before result ∧
      t = before ++ [(⟨.close,dir,[]⟩,r)] := by
  obtain ⟨x,a,b,eq,first,last⟩ := Script.bind_runs _ _ run
  obtain ⟨r,c,d,eq',close,done⟩ := Script.bind_runs _ _ last
  cases done
  exact ⟨a,r,first,by rw [eq,eq',Script.call_runs close,List.append_nil]⟩

def repository (path : String) (create : Bool) (plan : Unit → Probe Plan) :
    Script (Result Bytes) := do
  let raw := utf8 path
  if raw.length ≥ 4096 || raw.contains 0 then return .error "invalid repository path"
  if create then
    let made ← Script.call .mkdir 0 raw
    if made.errno != 0 then return .error "cannot create new repository"
  let dir ← Script.call .directory 0xffffffff raw
  if dir.errno == 20 then return .error "expected a Tig 1 directory"
  if dir.errno != 0 then return .error "cannot open repository"
  withDirectory dir.value create plan

end Tig
