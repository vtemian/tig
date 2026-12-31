import Guarantee
import Reject

namespace Tig

def directoryPath (path : String) :=
  (utf8 path).length < 4096 ∧ (0 : UInt8) ∉ utf8 path

inductive OpenedDir (path : String) : Bool → UInt32 → Trace → Prop where
  | old (r : Reply) : r.errno = 0 →
    OpenedDir path false r.value [(⟨.directory,0xffffffff,utf8 path⟩,r)]
  | new (m r : Reply) : m.errno = 0 → r.errno = 0 →
    OpenedDir path true r.value [(⟨.mkdir,0,utf8 path⟩,m),(⟨.directory,0xffffffff,utf8 path⟩,r)]

-- These are exactly the failures before the first transaction. A created
-- directory can exist even if a later open, lock or parent sync fails.
def AccessError (s : String) :=
  s ∈ ["invalid repository path","cannot create new repository","expected a Tig 1 directory",
    "cannot open repository","cannot acquire repository lock","parent directory sync failed"]

theorem access_exit {s} (early : AccessError s) : status s = 1 := by
  simp only [AccessError,List.mem_cons,List.not_mem_nil,or_false] at early
  rcases early with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def Entered (path : String) (create : Bool) (plan : Unit → Probe Plan) (t : Trace)
    (answer : Result Bytes) :=
  directoryPath path ∧ ∃ dir opening lock parent before rest closed action,
    OpenedDir path create dir opening ∧ Reply.errno lock = 0 ∧
    (if create then Script.Runs (syncParent dir) parent true else parent = []) ∧
    t = opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ before ++ rest ++ [(⟨.close,dir,[]⟩,closed)] ∧
    Script.Runs ((plan ()).run dir) before action ∧ Script.Runs (finish dir action) rest answer

private theorem after_open {path create plan t answer opening dir}
    (valid : directoryPath path) (opened : OpenedDir path create dir opening)
    (run : Script.Runs (withDirectory dir create plan) t answer) :
    (∃ e, answer = .error e ∧ AccessError e) ∨ Entered path create plan (opening ++ t) answer := by
  obtain ⟨before,closed,lockedRun,rfl⟩ := released run
  have reached {lock : Reply} {parent exchanges}
      (ok : lock.errno = 0)
      (sync : if create then Script.Runs (syncParent dir) parent true else parent = [])
      (eq : before = [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ exchanges)
      (tx : Script.Runs (transact dir (plan ())) exchanges answer) :
      Entered path create plan (opening ++ (before ++ [(⟨.close,dir,[]⟩,closed)])) answer := by
    obtain ⟨action,reads,rest,rfl,probe,finish⟩ := Script.bind_runs _ _ tx
    exact ⟨valid,dir,opening,lock,parent,reads,rest,closed,action,opened,ok,sync,
      by simp [eq,List.append_assoc],probe,finish⟩
  cases create <;> simp only [locked,Bool.false_eq_true,↓reduceIte,pure_step] at lockedRun
  · obtain ⟨r,_,xs,rfl,call,h⟩ := Script.bind_runs _ _ lockedRun
    split at h
    · cases h; exact .inl ⟨_,rfl,by simp [AccessError]⟩
    · next good =>
      exact .inr (reached (lock := r) (by simpa using good) (parent := []) rfl
        (by rw [Script.call_runs call]; rfl) h)
  · obtain ⟨r,_,xs,rfl,call,h⟩ := Script.bind_runs _ _ lockedRun
    split at h
    · cases h; exact .inl ⟨_,rfl,by simp [AccessError]⟩
    · next good =>
      obtain ⟨synced,parent,rest,rfl,sync,done⟩ := Script.bind_runs _ _ h
      cases synced
      · cases done; exact .inl ⟨_,rfl,by simp [AccessError]⟩
      · exact .inr (reached (lock := r) (by simpa using good) (parent := parent) sync
          (by simp [Script.call_runs call]) done)

theorem access {path create plan t answer}
    (run : Script.Runs (repository path create plan) t answer) :
    (∃ e, answer = .error e ∧ AccessError e) ∨ Entered path create plan t answer := by
  cases create <;> simp only [repository,Bool.false_eq_true,↓reduceIte,pure_step] at run <;> split at run
  · cases run; exact .inl ⟨_,rfl,by simp [AccessError]⟩
  · next valid =>
    obtain ⟨dir,_,tail,rfl,call,h⟩ := Script.bind_runs _ _ run
    rw [Script.call_runs call]
    split at h
    · cases h; exact .inl ⟨_,rfl,by simp [AccessError]⟩
    · split at h
      · cases h; exact .inl ⟨_,rfl,by simp [AccessError]⟩
      · next good =>
        exact after_open (by simpa [directoryPath] using valid) (.old dir (by simpa using good)) h
  · cases run; exact .inl ⟨_,rfl,by simp [AccessError]⟩
  · next valid =>
    obtain ⟨m,_,_,rfl,made,h⟩ := Script.bind_runs _ _ run
    rw [Script.call_runs made]
    split at h
    · cases h; exact .inl ⟨_,rfl,by simp [AccessError]⟩
    · next created =>
      obtain ⟨dir,_,tail,rfl,call,last⟩ := Script.bind_runs _ _ h
      rw [Script.call_runs call]
      split at last
      · cases last; exact .inl ⟨_,rfl,by simp [AccessError]⟩
      · split at last
        · cases last; exact .inl ⟨_,rfl,by simp [AccessError]⟩
        · next good =>
          rw [← List.append_assoc]
          exact after_open (by simpa [directoryPath] using valid)
            (.new m dir (by simpa using created) (by simpa using good)) last

-- Invert the planner on any successful repository path, including init.
-- The result carries both traces, so subsequent proofs can use their
-- actual stable reads and installation result rather than a second run.
theorem repository_success {path create plan t bytes}
    (run : Script.Runs (repository path create plan) t (.ok bytes)) :
    directoryPath path ∧ ∃ dir opening lock parent before rest closed action,
      OpenedDir path create dir opening ∧ Reply.errno lock = 0 ∧
      (if create then Script.Runs (syncParent dir) parent true else parent = []) ∧
      t = opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ before ++ rest ++ [(⟨.close,dir,[]⟩,closed)] ∧
      Script.Runs ((plan ()).run dir) before (.ok action) ∧
      Script.Runs (finish dir (.ok action)) rest (.ok bytes) := by
  rcases access run with ⟨_,bad,_⟩ | ⟨valid,dir,o,l,s,a,b,c,x,opened,lock,sync,eq,read,last⟩
  · contradiction
  · cases x with
    | error => cases last
    | ok action => exact ⟨valid,dir,o,l,s,a,b,c,action,opened,lock,sync,eq,read,last⟩

theorem repository_conflict {path create plan t}
    (run : Script.Runs (repository path create plan) t (.error "conflict")) :
    NoInstall t ∧ ∃ dir before, Probe.ReadOnly before ∧
      Script.Runs ((plan ()).run dir) before (.error "conflict") ∧
      ∃ opening closed, t = opening ++ before ++ [(⟨.close,dir,[]⟩,closed)] := by
  refine ⟨repository_safe run,?_⟩
  rcases access run with ⟨e,eq,bad⟩ | ⟨_,dir,o,l,s,a,b,c,x,_,_,_,eq,read,last⟩
  · cases eq; exact False.elim (by simp [AccessError] at bad)
  · cases x with
    | error =>
      cases last
      exact ⟨dir,a,Probe.readonly _ _ read,read,_,c,by simpa only [List.append_nil] using eq⟩
    | ok action =>
      cases action with
      | answer => cases last
      | publish => exact False.elim (post_plan last rfl)

end Tig
