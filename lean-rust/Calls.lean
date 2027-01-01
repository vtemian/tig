import Progress

namespace Tig.Script

-- Forget the erased witness. Running a one-request script uses the
-- same interpreter as main, including the empty-write fast path.
def action {α} (p : Script α) : IO α := do
  return (← execute p).val

def single (q : Request) : IO Reply := action (.ask q .done)

theorem action_ask {α} (q : Request) (k : Reply → Script α) :
    action (.ask q k) = (do
      let r ← single q
      action (k r)) := by
  funext w
  simp only [single,action,execute,Bind.bind,Pure.pure,EStateM.bind,EStateM.pure]
  split <;> rename_i result value state eq
  all_goals split at eq <;> simp_all
  all_goals split at eq <;> simp_all
  rw [← eq.1]

theorem single_realized {q w r v} (h : single q w = EStateM.Result.ok r v) :
    Realized q r := by
  change EStateM.bind (execute (.ask q .done)) (fun x => EStateM.pure x.val) w =
    EStateM.Result.ok r v at h
  unfold EStateM.bind EStateM.pure at h
  split at h
  · next result _ _ =>
    cases h
    obtain ⟨_,run,all⟩ := result.property
    cases run with
    | ask tail =>
      cases tail
      exact all (q,result.val) (by simp)
  · contradiction

-- The trace ends immediately before the residual script. All completed
-- requests thread the actual IO state, with no synthetic future replies.
inductive At {α} : Script α → IO.RealWorld → Trace → Script α → IO.RealWorld → Prop where
  | here (p w) : At p w [] p w
  | next {q k w r u t p v} :
      single q w = EStateM.Result.ok r u → At (k r) u t p v →
      At (.ask q k) w ((q,r)::t) p v

theorem single_issued {q w r v} (h : single q w = EStateM.Result.ok r v) :
    ∃ t, Issued q w t r v := by
  change EStateM.bind (execute (.ask q .done)) (fun x => EStateM.pure x.val) w =
    EStateM.Result.ok r v at h
  unfold EStateM.bind EStateM.pure at h
  split at h
  · next result _ ret => cases h; exact issued ret
  · contradiction

-- One inner list for each completed outer request. Both levels thread
-- the same IO world. Empty writes contribute an empty inner list.
inductive Issuances :
    IO.RealWorld → Trace → List Transfer.Calls → IO.RealWorld → Prop where
  | nil (w) : Issuances w [] [] w
  | next {q w calls r mid tail later v} :
      Issued q w calls r mid → Issuances mid tail later v →
      Issuances w ((q,r)::tail) (calls::later) v

theorem At.issued {α} {p rest : Script α} {w t v} (h : At p w t rest v) :
    ∃ calls, Issuances w t calls v := by
  induction h with
  | here => exact ⟨_,.nil _⟩
  | next ret _ ih =>
    obtain ⟨_,first⟩ := single_issued ret
    obtain ⟨_,later⟩ := ih
    exact ⟨_,.next first later⟩

theorem Issued.read_bytes {q w calls r v} (h : Issued q w calls r v)
    (read : q.op = .read) (ok : r.errno = 0) : r.bytes = Transfer.bytesIn calls := by
  cases h with
  | read _ _ run => exact Transfer.received run ok
  | empty wrong _ | write wrong _ _ _ => rw [read] at wrong; contradiction
  | other => contradiction

theorem Issued.written {q w calls r v} (h : Issued q w calls r v)
    (write : q.op = .write) :
    Transfer.bytesOut calls <+: q.bytes ∧ (r.errno = 0 → Transfer.bytesOut calls = q.bytes) := by
  cases h with
  | read wrong _ _ => rw [write] at wrong; contradiction
  | empty _ nil =>
    have eq : q.bytes = [] := List.length_eq_zero_iff.mp ((Packed.length q.raw).trans nil)
    exact ⟨List.nil_prefix,fun _ => eq.symm⟩
  | write _ _ _ run => exact Transfer.sent run
  | other => contradiction

theorem At.resume {α} {p rest : Script α} {w t v} (h : At p w t rest v) :
    action p w = action rest v := by
  induction h with
  | here => rfl
  | next answer _ ih =>
    rw [action_ask]
    simp only [Bind.bind,EStateM.bind,answer]
    exact ih

theorem At.prefix {α} {p rest : Script α} {w t v} (h : At p w t rest v) :
    Partial p t ∧ ∀ pair ∈ t, Realized pair.1 pair.2 := by
  induction h with
  | here => exact ⟨.stop _,by simp⟩
  | next answer _ ih =>
    exact ⟨.next ih.1,List.forall_mem_cons.mpr ⟨single_realized answer,ih.2⟩⟩

theorem At.finished {α} {p : Script α} {w t v a} (h : At p w t (.done a) v) :
    Runs p t a := by
  generalize eq : done a = rest at h
  induction h with
  | here => subst_vars; exact .done _
  | next _ _ ih => exact .ask (ih eq)

theorem returned {α} (p : Script α) {w a v}
    (h : action p w = EStateM.Result.ok a v) : ∃ t, At p w t (.done a) v := by
  induction p generalizing w with
  | done b =>
    change EStateM.Result.ok b w = EStateM.Result.ok a v at h
    cases h
    exact ⟨_,.here _ _⟩
  | ask q k ih =>
    rw [action_ask] at h
    simp only [Bind.bind,EStateM.bind] at h
    split at h
    · next r _ step =>
      obtain ⟨_,later⟩ := ih r h
      exact ⟨_,.next step later⟩
    · contradiction

theorem failed {α} (p : Script α) {w e v}
    (h : action p w = EStateM.Result.error e v) :
    ∃ t q k u, At p w t (.ask q k) u ∧ single q u = EStateM.Result.error e v := by
  induction p generalizing w with
  | done b =>
    change EStateM.Result.ok b w = EStateM.Result.error e v at h
    contradiction
  | ask q k ih =>
    rw [action_ask] at h
    simp only [Bind.bind,EStateM.bind] at h
    split at h
    · next r _ step =>
      obtain ⟨_,_,_,_,later,err⟩ := ih r h
      exact ⟨_,_,_,_,.next step later,err⟩
    · next step =>
      cases h
      exact ⟨_,_,_,_,.here _ _,step⟩

theorem At.unique {α} {p rest other : Script α} {w t u v}
    (h : At p w t rest u) (same : At p w t other v) : rest = other ∧ u = v := by
  induction h with
  | here => cases same; exact ⟨rfl,rfl⟩
  | next first _ ih =>
    cases same with
    | next second later =>
      rw [first] at second
      cases second
      exact ih later

end Tig.Script

namespace Tig

-- An IO exception is distinct from errno, which is an ordinary reply
-- to the interpreter. Both directions preserve the returned world.
theorem main_error {w e v} : main w = EStateM.Result.error e v ↔
    ∃ t q k u, Script.At program w t (.ask q k) u ∧
      Script.single q u = EStateM.Result.error e v := by
  constructor
  · exact Script.failed program
  · rintro ⟨t,q,k,u,atCall,failed⟩
    change Script.action program w = _
    rw [atCall.resume,Script.action_ask]
    simp only [Bind.bind,EStateM.bind,failed]

theorem main_exit {w a v} : main w = EStateM.Result.ok a v ↔
    ∃ t, Script.At program w t (.done a) v ∧ Exited t a := by
  constructor
  · intro h
    obtain ⟨t,here⟩ := Script.returned program h
    have run := here.finished
    obtain ⟨inv,safe⟩ := entry run
    exact ⟨t,here,inv,program_codes run,safe,here.prefix.2,fun _ fit args =>
      argv_outcome fit args run⟩
  · rintro ⟨_,atEnd,_⟩
    exact atEnd.resume

theorem main_calls {w a v} (h : main w = EStateM.Result.ok a v) :
    ∃ t calls, Script.At program w t (.done a) v ∧ Exited t a ∧ Script.Issuances w t calls v := by
  obtain ⟨t,here,exit⟩ := main_exit.mp h
  obtain ⟨calls,actual⟩ := here.issued
  exact ⟨t,calls,here,exit,actual⟩

theorem main_prefix {w t p u} (here : Script.At program w t p u) :
    (∀ pair ∈ t, Script.Realized pair.1 pair.2) ∧
    ∀ given : List Bytes, given.length < 2^32 → Argv given t → Executing given t := by
  exact ⟨here.prefix.2,fun _ fit argv => argv_cut fit argv here.prefix.1⟩

end Tig
