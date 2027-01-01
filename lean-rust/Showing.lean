import ActualFrame

namespace Tig.Tx
open Numbered

abbrev Answer := Option (Result Bytes)

def Failed (answer : Answer) := answer = none ∨ ∃ e, answer = some (.error e)

def ReadOnly (dir : UInt32) (t : Trace) (answer : Answer) :=
  match answer with
  | none => Probe.Walking dir t
  | some result => (∃ e, result = Except.error e) ∧ Probe.Walk dir t

def Response (dir : UInt32) (p : Proposal) (t : Trace) (answer : Answer) :=
  (answer = none ∧ t = []) ∨
  ∃ r, t = [(⟨.sync,dir,[]⟩,r)] ∧ (answer = none ∨ answer = some (Recording.report p r))

def Visible (dir : UInt32) (p : Proposal) (t ops : Trace) (answer : Answer) :=
  ∃ first journal tail mid last,
    t = ops ++ (⟨.sync,dir,[]⟩,first)::(journal ++ tail) ∧
    Step.Completed dir 0 (objectSteps p.batch) ops mid ∧ first.errno = 0 ∧
    Step.Completed dir mid (Step.replace "journal" p.bytes) journal last ∧
    Step.Replacement.Installed dir "journal" p.bytes journal last ∧ Response dir p tail answer

def Finish (dir : UInt32) (p : Proposal) (t : Trace) (answer : Answer) :=
  (Failed answer ∧ Visibility.Stopped p dir t) ∨ ∃ ops, Visible dir p t ops answer

variable {dir : UInt32} {p : Proposal} {t ops rest pre review : Trace} {answer : Answer}

theorem visible {fd tail} (done : Step.Completed dir 0 (visibleSteps p) t fd)
    (last : Response dir p tail answer) : ∃ ops, Visible dir p (t ++ tail) ops answer := by
  unfold visibleSteps at done
  rw [List.append_assoc] at done
  obtain ⟨xs,_,mid,rfl,earlier,after⟩ := Step.cut done
  cases after with
  | @cons _ _ first _ journal _ ok replaced =>
    exact ⟨xs,first,journal,tail,mid,fd,by simp [List.append_assoc,Step.request],
      earlier,eq_of_beq ok,replaced,Step.Replacement.installed replaced,last⟩

theorem pending (run : Script.Partial (p.install dir) t) : Finish dir p t none := by
  rcases Visibility.interrupted run with stop | ⟨_,done⟩ | ⟨r,_,_,done,rfl⟩
  · exact .inl ⟨.inl rfl,stop⟩
  · exact .inr (by simpa using visible done (answer := none) (tail := []) (.inl ⟨rfl,rfl⟩))
  · exact .inr (visible done (.inr ⟨r,rfl,.inl rfl⟩))

theorem finished {result} (run : Recording.Outcome p dir t result) :
    Finish dir p t (some result) := by
  rcases run with ⟨e,rfl,pre,s,rest,_,fd,r,tail,front,done,rfl,bad,abort,_⟩ |
    ⟨r,⟨_,_,done,rfl⟩,rfl⟩
  · refine .inl ⟨.inr ⟨e,rfl⟩,Visibility.stopped front done ?_⟩
    refine .inr ⟨s,rest,r,tail,rfl,rfl,bad,?_⟩
    unfold Step.abort at abort
    split at abort
    · next owns => cases abort with
      | ask close => cases close; exact .inr ⟨owns,_,rfl⟩
    · cases abort; exact .inl rfl
  · exact .inr (visible done (.inr ⟨r,rfl,.inr rfl⟩))

def Shows (dir : UInt32) (t ops : Trace) (p : Proposal) (check : Meaning) :=
  ∀ (disk : Trace → Probe.Files) (before : Trace), Probe.Stable dir (disk before) t →
    Visibility.Honors disk dir before (Renames.ordered p.batch) ops →
    BoundedObjects (disk (before ++ ops)) → Post (disk before) (disk (before ++ ops)) p check

-- The witnesses for the call split, dictionary and installed object
-- prefix precede every quantifier over host images.
def Showing (dir : UInt32) (v : View) (front : Bytes) (a : Dictionary) (seed : a.Seeded)
    (name id : String) (t : Trace) (answer : Answer) (check : Meaning) :=
  ReadOnly dir t answer ∨
  ∃ (pre review rest : Trace) (p : Proposal), t = (pre ++ review) ++ rest ∧ p.prior = v ∧
    p.row.name = name ∧ p.row.expected = id ∧ Probe.Stage dir (pre ++ review) [] p.batch ∧
    Written dir front a seed (pre ++ review) review p ∧
    ((Failed answer ∧ Visibility.Stopped p dir rest) ∨
      ∃ ops, Visible dir p rest ops answer ∧ Shows dir (pre ++ review) ops p check)

variable {v : View} {row : Row} {g : Option String} {pending : Batch} {check goal : Meaning}
  {front : Bytes} {a : Dictionary} {seed : a.Seeded} {ms : List Permit.Layout}

theorem authorized_effect (old : Prefix v front a seed)
    (made : Prepared dir v row g pre pending check)
    (syntaxOk : (row.expected.isEmpty || hexWord 64 row.expected) = true)
    (yes : Publication.Approved dir v pending row g review p)
    (passed : Permit.Passed dir (pre ++ review) p ms)
    (outcome : Finish dir p rest answer) :
    Showing dir v front a seed row.name row.expected ((pre ++ review) ++ rest) answer check := by
  obtain ⟨tip,written⟩ := record old yes syntaxOk passed
  have batch := yes.2.1
  have stage := made.1.then_stage (Probe.Stage.unchanged yes.2.2.2.2.1.2.1.walk)
  refine .inr ⟨pre,review,rest,p,rfl,yes.1,congrArg Row.name yes.2.2.1,
    congrArg Row.expected yes.2.2.1,batch.symm ▸ stage,written,?_⟩
  rcases outcome with stopped | ⟨ops,vis⟩
  · exact .inl stopped
  refine .inr ⟨ops,vis,?_⟩
  obtain ⟨_,_,_,_,_,_,files,_⟩ := vis
  rw [batch] at files
  intro disk before stable host limit
  rw [batch] at host
  exact made.shows yes files tip disk before stable host limit

theorem returned {out result} (old : Prefix v front a seed)
    (made : Prepared dir v row g pre pending check)
    (syntaxOk : (row.expected.isEmpty || hexWord 64 row.expected) = true)
    (guard : g ≠ some "")
    (run : Script.Runs ((prepare v pending row g).run dir) review out)
    (passed : ∀ p, out = .ok p → ∃ ms, Permit.Passed dir (pre ++ review) p ms)
    (last : Script.Runs (finish dir (out.map Plan.publish)) rest result) :
    Showing dir v front a seed row.name row.expected ((pre ++ review) ++ rest) (some result) check := by
  rcases Publication.returned guard run last with ⟨e,_,_,rfl,rfl,_⟩ | ⟨p,eq,yes,done⟩
  · rw [List.append_nil]
    exact .inl ⟨⟨e,rfl⟩,made.1.1.join (Probe.walk run)⟩
  · obtain ⟨_,allowed⟩ := passed p eq
    exact authorized_effect old made syntaxOk yes allowed (finished done)

theorem derive {name id} (strengthen : ∀ f final p, check f final p → goal f final p)
    (h : Showing dir v front a seed name id t answer check) :
    Showing dir v front a seed name id t answer goal := by
  rcases h with read | ⟨l,r,u,p,eq,prior,ref,expected,stage,written,last⟩
  · exact .inl read
  refine .inr ⟨l,r,u,p,eq,prior,ref,expected,stage,written,?_⟩
  rcases last with stopped | ⟨ops,vis,post⟩
  · exact .inl stopped
  refine .inr ⟨ops,vis,?_⟩
  intro disk before stable host limit
  obtain ⟨placed,auth,facts⟩ := post disk before stable host limit
  exact ⟨placed,auth,fun closed => strengthen _ _ _ (facts closed)⟩

end Tig.Tx
