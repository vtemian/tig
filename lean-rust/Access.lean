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

inductive Made (path : String) : Bool → Trace → Prop where
  | old : Made path false []
  | new (r : Reply) : r.errno = 0 → Made path true [(⟨.mkdir,0,utf8 path⟩,r)]

inductive Denied (path : String) : Bool → Trace → String → Prop where
  | invalid {create} : ¬ directoryPath path → Denied path create [] "invalid repository path"
  | mkdir (m : Reply) : directoryPath path → m.errno ≠ 0 →
    Denied path true [(⟨.mkdir,0,utf8 path⟩,m)] "cannot create new repository"
  | directory {create pre} (r : Reply) : directoryPath path → Made path create pre → r.errno ≠ 0 →
    Denied path create (pre ++ [(⟨.directory,0xffffffff,utf8 path⟩,r)])
      (if r.errno == 20 then "expected a Tig 1 directory" else "cannot open repository")
  | lock {create dir ops} (r closed : Reply) : directoryPath path → OpenedDir path create dir ops →
    r.errno ≠ 0 → Denied path create (ops ++ [(⟨.lock,dir,[]⟩,r),(⟨.close,dir,[]⟩,closed)])
      "cannot acquire repository lock"
  | parent {dir ops sync} (r closed : Reply) : directoryPath path → OpenedDir path true dir ops →
    r.errno = 0 → Script.Runs (syncParent dir) sync false →
    Denied path true (ops ++ ([(⟨.lock,dir,[]⟩,r)] ++ sync ++ [(⟨.close,dir,[]⟩,closed)]))
      "parent directory sync failed"

theorem sync_safe {dir sync ok} (run : Script.Runs (syncParent dir) sync ok) : NoInstall sync := by
  suffices safe : SafeExit (syncParent dir) ok from safe run
  simp only [syncParent,pure_step]
  apply safe_call (by simp)
  intro parent
  split
  · exact safe_done
  · apply safe_call (by simp)
    intro synced
    apply safe_call (by simp)
    exact fun _ => safe_done

theorem OpenedDir.safe {path create dir ops} (h : OpenedDir path create dir ops) : NoInstall ops := by
  cases h <;> simp [NoInstall]

theorem Denied.reason {path create t e} (h : Denied path create t e) : AccessError e := by
  cases h <;> simp [AccessError]
  split <;> simp_all

theorem Denied.safe {path create t e} (h : Denied path create t e) : NoInstall t := by
  cases h with
  | invalid | mkdir => simp [NoInstall]
  | directory _ _ made _ => cases made <;> simp [NoInstall]
  | lock _ _ _ opened _ => exact no_install_append opened.safe (by simp [NoInstall])
  | parent _ _ _ opened _ sync =>
    exact no_install_append opened.safe (no_install_append
      (no_install_append (by simp [NoInstall]) (sync_safe sync)) (by simp [NoInstall]))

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
    (∃ e, answer = .error e ∧ Denied path create (opening ++ t) e) ∨ Entered path create plan (opening ++ t) answer := by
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
    · next refused =>
      cases h
      rw [Script.call_runs call]
      exact .inl ⟨_,rfl,.lock r closed valid opened (by simpa using refused)⟩
    · next good =>
      exact .inr (reached (lock := r) (by simpa using good) (parent := []) rfl
        (by rw [Script.call_runs call]; rfl) h)
  · obtain ⟨r,_,xs,rfl,call,h⟩ := Script.bind_runs _ _ lockedRun
    split at h
    · next refused =>
      cases h
      rw [Script.call_runs call]
      exact .inl ⟨_,rfl,.lock r closed valid opened (by simpa using refused)⟩
    · next good =>
      obtain ⟨synced,parent,rest,rfl,sync,done⟩ := Script.bind_runs _ _ h
      cases synced
      · cases done
        rw [Script.call_runs call,List.append_nil parent]
        exact .inl ⟨_,rfl,.parent r closed valid opened (by simpa using good) sync⟩
      · exact .inr (reached (lock := r) (by simpa using good) (parent := parent) sync
          (by simp [Script.call_runs call]) done)

theorem access {path create plan t answer}
    (run : Script.Runs (repository path create plan) t answer) :
    (∃ e, answer = .error e ∧ Denied path create t e) ∨ Entered path create plan t answer := by
  cases create <;> simp only [repository,Bool.false_eq_true,↓reduceIte,pure_step] at run <;> split at run
  · next invalid =>
    cases run
    exact .inl ⟨_,rfl,.invalid (by simp [directoryPath] at *; grind)⟩
  · next valid =>
    obtain ⟨dir,_,tail,rfl,call,h⟩ := Script.bind_runs _ _ run
    rw [Script.call_runs call]
    split at h
    · next failed =>
      cases h
      have denied := Denied.directory dir (by simpa [directoryPath] using valid : directoryPath path)
        .old (by rw [eq_of_beq failed]; decide)
      rw [if_pos failed] at denied
      exact .inl ⟨_,rfl,denied⟩
    · next not20 =>
      split at h
      · next failed =>
        cases h
        have denied := Denied.directory dir (by simpa [directoryPath] using valid : directoryPath path)
          .old (by simpa using failed)
        rw [if_neg not20] at denied
        exact .inl ⟨_,rfl,denied⟩
      · next good =>
        exact after_open (by simpa [directoryPath] using valid) (.old dir (by simpa using good)) h
  · next invalid =>
    cases run
    exact .inl ⟨_,rfl,.invalid (by simp [directoryPath] at *; grind)⟩
  · next valid =>
    obtain ⟨m,_,_,rfl,made,h⟩ := Script.bind_runs _ _ run
    rw [Script.call_runs made]
    split at h
    · next failed =>
      cases h
      exact .inl ⟨_,rfl,.mkdir m (by simpa [directoryPath] using valid) (by simpa using failed)⟩
    · next created =>
      obtain ⟨dir,_,tail,rfl,call,last⟩ := Script.bind_runs _ _ h
      rw [Script.call_runs call]
      split at last
      · next failed =>
        cases last
        have denied := Denied.directory dir (by simpa [directoryPath] using valid : directoryPath path)
          (.new m (by simpa using created)) (by rw [eq_of_beq failed]; decide)
        rw [if_pos failed] at denied
        exact .inl ⟨_,rfl,denied⟩
      · next not20 =>
        split at last
        · next failed =>
          cases last
          have denied := Denied.directory dir (by simpa [directoryPath] using valid : directoryPath path)
            (.new m (by simpa using created)) (by simpa using failed)
          rw [if_neg not20] at denied
          exact .inl ⟨_,rfl,denied⟩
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
  · cases eq; exact False.elim (by have := bad.reason; simp [AccessError] at this)
  · cases x with
    | error =>
      cases last
      exact ⟨dir,a,Probe.readonly _ _ read,read,_,c,by simpa only [List.append_nil] using eq⟩
    | ok action =>
      cases action with
      | answer => cases last
      | publish => exact False.elim (post_plan last rfl)

end Tig
