import Reopened

namespace Tig.Power
open Numbered Continuity

variable {args : List String} {path id q name expected : String} {t out : Trace}
  {exit : UInt32} {answer : Result Bytes} {value : Option Bytes}
  {f : Probe.Files} {raw : Bytes} {v : View}

def Listed (rows : List Row) (id : String) :=
  WireIndex.Listed (utf8 id) (WireFrame.written rows).reverse

theorem listed_iff : Listed (v.rows.map Prod.fst) id ↔ seen v.log id = true := by
  rw [Listed,WireFrame.written,← List.map_reverse]
  exact ⟨BranchDecision.seen_live,Existing.listed⟩

def catReply (id q : String) : QueryResult := fun rows disk result =>
  (¬ Listed rows id ∧ result = .error "unpublished snapshot") ∨
    (Listed rows id ∧ ∃ value, Contents.readFile disk id q = some value ∧ result = Contents.reply value)

theorem cli_cat_reopen (which : route args = some (path,Command.words (.cat id q)))
    (run : Script.Runs (choose args) t exit) : Reopened path t exit (catReply id q) := by
  apply query_reopen (fun v => v.cat id q) rfl rfl (fun _ => rfl) which run
  intro dir replay v work result disk _ h closed _ files
  by_cases live : seen v.log id = true
  · have tree := ((closed_iff _ _).mp closed).published live
    exact .inr ⟨listed_iff.mpr live,Contents.answered (Lookup.cat h) live tree files⟩
  · rw [View.cat,published_only v id (Bool.eq_false_iff.mpr live)] at h
    cases h
    exact .inl ⟨fun hit => live (listed_iff.mp hit),rfl⟩

def listReply (id : String) : QueryResult := fun rows disk result =>
  (¬ Listed rows id ∧ result = .error "unpublished snapshot") ∨
    (Listed rows id ∧ ∃ m, Listing.Exact disk id m ∧ result = .ok (jsonObject m))

theorem cli_list_reopen (which : route args = some (path,Command.words (.list id)))
    (run : Script.Runs (choose args) t exit) : Reopened path t exit (listReply id) := by
  apply query_reopen (fun v => do return jsonObject (← v.entries id)) rfl rfl (fun _ => rfl) which run
  intro dir replay v work result disk _ h closed stable files
  by_cases live : seen v.log id = true
  · have tree := ((closed_iff _ _).mp closed).published live
    rcases Probe.split_any h with ⟨_,rfl,bad⟩ | ⟨m,_,_,rfl,read,done⟩
    · exact False.elim (Listing.broken live tree files (Listing.failed bad))
    · cases done
      rw [List.append_nil] at stable
      exact .inr ⟨listed_iff.mpr live,m,(Listing.listed read).exact stable,rfl⟩
  · rw [View.entries,published_only v id (Bool.eq_false_iff.mpr live)] at h
    cases h
    exact .inl ⟨fun hit => live (listed_iff.mp hit),rfl⟩

def FileReply (value : Option Bytes) (answer : Result Bytes) (out : Trace) (exit : UInt32) :=
  match value with
  | none => BranchDecision.Rejected answer out exit "unknown key" 1
  | some bytes => answer = Except.ok bytes ∧ Delivered (Except.ok bytes) out exit

theorem file_reply (sent : Delivered answer out exit) (eq : answer = Contents.reply value) :
    FileReply value answer out exit := by
  subst answer
  cases value with
  | none => exact BranchDecision.rejected sent rfl (by decide)
  | some => exact ⟨rfl,sent⟩

def ReadsVersion (dir : UInt32) (under : Trace) (answer : Result Bytes) (out : Trace)
    (exit : UInt32) (value : Option Bytes) (version : Version) :=
  ∀ disk, Extends version.2 disk → Reading dir under version.1 disk → FileReply value answer out exit

-- A read of the retained ID has the same value after either restart
-- choice, including the case where that path has been deleted.
theorem cli_cat_after (kept : Retained f raw name expected id)
    (bytes : Tx.Readback f id q value)
    (which : route args = some (path,Command.words (.cat id q)))
    (run : Script.Runs (choose args) t exit) :
    ∃ ops out answer, t = ops ++ out ∧ Delivered answer out exit ∧
      ((∃ e, Denied path false ops e ∧ answer = .error e) ∨
       ∃ dir opening lock under closed, directoryPath path ∧ OpenedDir path false dir opening ∧
         Reply.errno lock = 0 ∧
         ops = opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ under ++ [(⟨.close,dir,[]⟩,closed)] ∧
         ∀ s, Run (raw,f) s → ReadsVersion dir under answer out exit value s.1 ∧
           ReadsVersion dir under answer out exit value s.2) := by
  obtain ⟨ops,out,answer,rfl,sent,opened⟩ := cli_cat_reopen which run
  refine ⟨_,_,_,rfl,sent,?_⟩
  rcases opened with bad | ⟨dir,opening,lock,under,closed,valid,dirOK,held,rfl,reply⟩
  · exact .inl bad
  refine .inr ⟨dir,opening,lock,under,closed,valid,dirOK,held,rfl,?_⟩
  have check (version) (h : Available f name expected id version) :
      ReadsVersion dir under answer out exit value version := by
    obtain ⟨v,_,decoded,grow,pub,_⟩ := h
    intro disk more reads
    rcases reply _ _ disk v decoded more reads with ⟨no,_⟩ | ⟨_,actual,found,eq⟩
    · exact False.elim (no (listed_iff.mpr pub))
    have same := Option.some.inj (found.symm.trans (bytes.2.2 disk (grow.trans more)))
    exact file_reply sent (same ▸ eq)
  exact fun s later => ⟨check _ (kept s later).1,check _ (kept s later).2⟩

end Tig.Power
