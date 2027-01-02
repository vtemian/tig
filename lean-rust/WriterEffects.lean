import Showing
import MergeDecision

namespace Tig.Tx
open Numbered

variable {dir : UInt32} {v : View} {name id other : String} {g : Option String}
  {t rest before replay : Trace} {p : Proposal} {answer : Answer}
  {front : Bytes} {a : Dictionary} {seed : a.Seeded}

def Call (script : Script (Result Bytes)) (t : Trace) : Answer → Prop
  | none => Script.Partial script t
  | some result => Script.Runs script t result

-- Only actual replies belong to t. In particular no hypothetical reply
-- to an unfinished rename is passed to the install classifier.
theorem submitted {writer : Probe Proposal}
    (h : Call (transact dir (Writing.submit writer)) t answer) :
    ReadOnly dir t answer ∨
    ∃ pre p rest, t = pre ++ rest ∧ Script.Runs (writer.run dir) pre (.ok p) ∧
      Finish dir p rest answer := by
  cases answer with
  | none =>
    rcases Script.Partial.bind_cases _ _ h with early | ⟨_,_,_,rfl,plan,tail⟩
    · exact .inl (Probe.walking early)
    obtain ⟨out,run,rfl⟩ := Writing.planned plan
    cases out with
    | error =>
      cases tail
      rw [List.append_nil]
      exact .inl (Or.inl (Probe.walk run))
    | ok p => exact .inr ⟨_,p,_,rfl,run,pending (partial_install tail)⟩
  | some result =>
    obtain ⟨_,out,_,rfl,run,last⟩ := Writing.completed h
    cases out with
    | error e =>
      cases last
      rw [List.append_nil]
      exact .inl ⟨⟨e,rfl⟩,Probe.walk run⟩
    | ok p => exact .inr ⟨_,p,_,rfl,run,finished (Recording.recorded (finish_cases last))⟩

theorem prepend (first : Probe.Walk dir before) (read : ReadOnly dir t answer) :
    ReadOnly dir (before ++ t) answer := by
  cases answer with
  | some => exact ⟨read.1,first.join read.2⟩
  | none =>
    rcases (show Probe.Walking dir t from read) with walk | ⟨pre,n,f,walk,ok,more⟩
    · exact Or.inl (first.join walk)
    change Probe.Walking dir (before ++ t)
    refine .inr ⟨before ++ pre,n,f,first.join walk,ok,?_⟩
    rcases more with rfl | ⟨r,rfl⟩
    · exact .inl (List.append_assoc _ _ _).symm
    · exact .inr ⟨r,(List.append_assoc _ _ _).symm⟩

theorem committing {row pending check} (old : Prefix v front a seed)
    (made : Prepared dir v row g before pending check)
    (syntaxOk : (row.expected.isEmpty || hexWord 64 row.expected) = true)
    (passed : ∀ p pre, Script.Runs ((prepare v pending row g).run dir) pre (.ok p) →
      ∃ ms, Permit.Passed dir (before ++ pre) p ms)
    (h : Script.Partial (transact dir (Writing.submit (prepare v pending row g))) t) :
    Showing dir v front a seed row.name row.expected (before ++ t) none check := by
  rcases submitted (answer := none) h with read | ⟨r,p,rest,rfl,run,last⟩
  · exact .inl (prepend made.1.1 read)
  · obtain ⟨_,permitted⟩ := passed p r run
    rw [← List.append_assoc]
    exact authorized_effect old made syntaxOk (Publication.approved run) permitted last

theorem initialized (seed : a.Seeded)
    (h : Call (transact dir (Command.init.plan [])) t answer) :
    Showing dir .blank magic a seed "main" "" t answer Initial := by
  rcases submitted (writer := Tig.init) h with read | ⟨pre,p,rest,rfl,run,last⟩
  · exact .inl read
  rcases GenesisOrder.prepared run with ⟨_,bad,_⟩ | ⟨b,_,_,rfl,stage,target⟩
  · contradiction
  exact authorized_effect (initial seed) (creating stage) rfl (Publication.approved target)
    (Permit.genesis run) last

theorem branch (old : Prefix v front a seed) (source : WireCache.Loaded dir replay v)
    (h : Call (transact dir (Writing.submit (fork v name id))) t answer) :
    Showing dir v front a seed name "" t answer (fun _ _ p => p.row.next = id) := by
  rcases submitted h with read | ⟨pre,p,rest,rfl,run,last⟩
  · exact .inl read
  have yes : Publication.Approved dir v [] (BranchDecision.row name id) none pre p :=
    Publication.approved run
  exact authorized_effect old (from_open source) rfl yes (Permit.branch run) last

theorem edited {b changes ms} (old : Prefix v front a seed) (valid : hexWord 64 id = true)
    (earlier : Probe.Stage dir before [] b)
    (ok : EditDecision.Accepted dir v name id other g b changes t p)
    (passed : Permit.Passed dir (before ++ t) p ms) (last : Finish dir p rest answer) :
    Showing dir v front a seed name id ((before ++ t) ++ rest) answer
      (EditFacts dir before b id other g changes) := by
  obtain ⟨_,work,r,rfl,ready,yes⟩ := ok
  rw [← List.append_assoc] at passed ⊢
  have syntaxOk : (id.isEmpty || hexWord 64 id) = true := by simp [valid]
  exact authorized_effect old (built valid earlier ready.1 ready.2.1) syntaxOk yes passed last

-- The external stage fixes the blob prefix for patches or the three
-- manifest reads for merges. Only successful proposals need permission
-- evidence. The concrete callers discharge it from their own runs below.
theorem edit_call {b changes} (old : Prefix v front a seed) (valid : hexWord 64 id = true)
    (earlier : Probe.Stage dir before [] b)
    (allowed : ∀ p pre, Script.Runs ((v.edit name id other g b changes).run dir) pre (.ok p) →
      ∃ ms, Permit.Passed dir (before ++ pre) p ms)
    (h : Call (transact dir (Writing.submit (v.edit name id other g b changes))) t answer) :
    Showing dir v front a seed name id (before ++ t) answer
      (EditFacts dir before b id other g changes) := by
  rcases submitted h with read | ⟨pre,p,_,rfl,run,last⟩
  · exact .inl (prepend earlier.1 read)
  obtain ⟨_,passed⟩ := allowed p pre run
  rw [← List.append_assoc]
  exact edited old valid earlier (EditDecision.approved_edit (Probe.edit_trace run)) passed last

def PatchFacts (dir : UInt32) (id : String) (parse : Unit → Result Patch) : Meaning :=
  fun f final p => ∃ edits before b, parse () = .ok edits ∧
    Payloads.work (parse ()).toOption = some (Trial.expected edits,Payloads.objects (Trial.blobs edits)) ∧
    PatchDecision.Staged dir edits before b ∧
    EditFacts dir before b id "" none (Trial.expected edits) f final p

theorem patched {parse} (old : Prefix v front a seed)
    (h : Call (transact dir (Writing.submit (v.patch name id parse))) t answer) :
    Showing dir v front a seed name id t answer (PatchFacts dir id parse) := by
  rcases submitted h with read | ⟨_,p,_,rfl,run,last⟩
  · exact .inl read
  obtain ⟨edits,b,_,⟨pass,parsed,work,pre,rfl,stage⟩,edit,_,_,permitted⟩ :=
    PatchDecision.approved run
  have earlier : Probe.Stage dir pre [] b := by obtain ⟨_,_,_,_,ok,_⟩ := stage; exact ok
  exact derive (fun _ _ _ facts => ⟨edits,pre,b,parsed,work,stage,facts⟩)
    (edited old pass.2.1 earlier edit permitted last)

def MergeFacts (dir : UInt32) (v : View) (a : Dictionary) (seed : a.Seeded)
    (id other : String) (g : Option String) : Meaning :=
  fun f final p => MergeDecision.valid g ∧ ∃ before changes,
    MergeSource.Inputs a (MergeDecision.events v) (Ancestry.numbered (a.index seed) v)
      dir v id other before changes ∧ EditFacts dir before [] id other g changes f final p

theorem merged (old : Prefix v front a seed) (source : MergeDecision.Source dir replay v a seed)
    (h : Call (transact dir (Writing.submit (v.mergeInto name id other g))) t answer) :
    Showing dir v front a seed name id t answer (MergeFacts dir v a seed id other g) := by
  rcases submitted h with read | ⟨_,p,_,rfl,run,last⟩
  · exact .inl read
  obtain ⟨changes,_,⟨pass,guard,pre,rfl,walk,inputs⟩,edit,_,_,permitted⟩ :=
    MergeDecision.approved source run
  exact derive (fun _ _ _ facts => ⟨guard,pre,changes,inputs,facts⟩)
    (edited old pass.2.1 (.unchanged walk) edit permitted last)

end Tig.Tx
