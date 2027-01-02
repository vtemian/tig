import Attempt

namespace Tig

theorem Delivered.error {e out code} (h : Delivered (.error e) out code) :
    code = status e ∧ ∃ r, out = [(⟨.write,2,line (utf8 e)⟩,r)] := by
  cases h; exact ⟨rfl,_,rfl⟩

-- The two early cases do not require a disk model. Once locked, require
-- stable reads up to the first I/O failure, if any. Even failed diagnostic
-- output preserves the distinction between an I/O failure and a conflict.
def Refuses (f : Probe.Files) (c : Command) :=
  ∀ args path t code, route args = some (path,c.words) → Script.Runs (choose args) t code →
    (NoInstall t ∧ code = 1 ∧ ∃ e ops out, t = ops ++ out ∧
      (e = "input error" ∨ AccessError e) ∧ Delivered (.error e) out code) ∨
    ∃ data input dir opening lock parent before rest closed out action answer,
      c.Input data input ∧ OpenedDir path c.create dir opening ∧ Reply.errno lock = 0 ∧
      (if c.create then Script.Runs (syncParent dir) parent true else parent = []) ∧
      t = (input ++ (opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ before ++ rest ++
        [(⟨.close,dir,[]⟩,closed)])) ++ out ∧
      Script.Runs ((c.plan data).run dir) before action ∧
      Script.Runs (finish dir action) rest answer ∧ Delivered answer out code ∧
      (Probe.Attempt dir f before → rest = [] ∧ NoInstall t ∧
        ((Probe.Reads dir f before ∧ code = 3 ∧ answer = .error "conflict" ∧
          ∃ r, out = [(⟨.write,2,line (utf8 "conflict")⟩,r)]) ∨
        (code = 1 ∧ ∃ e pre last, answer = .error e ∧ Probe.Missing e ∧ before = pre ++ last ∧
          Probe.Reads dir f pre ∧ Probe.Failure dir last)))

theorem command_refuses {f c} (names : Probe.Names f)
    (refused : ∀ data, Probe.inspect f (Command.plan c data) = .error "conflict") :
    Refuses f c := by
  intro args path t code selected run
  obtain ⟨ops,out,answer,rfl,db,sent⟩ := Command.finished selected run
  cases db with
  | stdin =>
    exact .inl ⟨no_install_append (by simp [NoInstall]) sent.safe,sent.error.1.trans (by decide),
      _,_,_,rfl,.inl rfl,sent⟩
  | attach stdin _ denied =>
    exact .inl ⟨no_install_append (no_install_append stdin.safe denied.safe) sent.safe,
      sent.error.1.trans (access_exit denied.reason),_,_,_,rfl,.inr denied.reason,sent⟩
  | @locked data input dir opening lock parent before rest closed action answer stdin _ opened
      acquired sync read ro install _ =>
    refine .inr ⟨_,_,_,_,_,_,_,_,_,_,_,_,stdin,opened,acquired,sync,rfl,read,install,sent,?_⟩
    intro io
    have parentSafe : NoInstall parent := by
      split at sync
      · exact sync_safe sync
      · rw [sync]; simp [NoInstall]
    have safe := no_install_append
      (no_install_append (no_install_append opened.safe
        (b := [(⟨Op.lock,dir,[]⟩,lock)]) (by simp [NoInstall])) parentSafe) ro.safe
    rcases Probe.attempted names read io with ⟨stable,result⟩ | ⟨e,pre,last,rfl,why,rfl,reads,fault⟩
    · have eq := result.symm.trans (refused data)
      clear result
      subst action
      cases install
      rw [List.append_nil]
      exact ⟨rfl,no_install_append (no_install_append stdin.safe
        (no_install_append safe (by simp [NoInstall]))) sent.safe,
        .inl ⟨stable,sent.error.1.trans (by decide),rfl,sent.error.2⟩⟩
    · cases install
      rw [List.append_nil]
      exact ⟨rfl,no_install_append (no_install_append stdin.safe
        (no_install_append safe (by simp [NoInstall]))) sent.safe,
        .inr ⟨sent.error.1.trans why.ordinary,e,pre,last,rfl,why,rfl,reads,fault⟩⟩

theorem wrong_guard_refused {f name expected incoming p required} (names : Probe.Names f)
    (ok : Probe.inspect f (mergePlan name expected incoming none) = .ok (.publish p))
    (valid : hexWord 64 required = true) (wrong : required ≠ p.row.next) :
    Refuses f (.merge name expected incoming (some required)) :=
  command_refuses names (fun _ => wrong_guard ok valid wrong)

theorem Ready.stale_commands {f v p dir t reply start i d l g old}
    (ready : Ready f v p) (fits : ShortStrings)
    (opened : Probe.inspect f openView = .ok v)
    (healthy : ClosedLog f v.log) (updateID : p.event.expected = some old)
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply))
    (later : FileSessions Admitted ((Step.program p.batch p.bytes).foldl (effect p) start)
      (overlay f p.batch) i d l)
    (survives : Bool) (saved : Extends d g)
    (file : g "journal" = some (journalBytes (i.crash survives))) (names : Probe.Names g) :
    (∃ bytes, g "journal" = some bytes ∧ framed (installed p) <+: bytes) ∧
    (∀ cmd, Refuses g (.edit cmd p.row.name old)) ∧
    (∀ incoming guard, Refuses g (.merge p.row.name old incoming guard)) := by
  obtain ⟨framed,edit,merge⟩ :=
    ready.stale_plans fits opened healthy updateID ack later survives saved file
  exact ⟨framed,fun cmd => command_refuses names (edit cmd),
    fun incoming guard => command_refuses names (fun _ => merge incoming guard)⟩

end Tig
