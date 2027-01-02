import VisibleRestart

namespace Tig.Power
open Tx Numbered Continuity

variable {dir : UInt32} {version : Version} {f g : Probe.Files} {raw : Bytes}
  {t work replay out : Trace} {name id receipt path : String} {c : Command} {data : Bytes}
  {answer : Result Bytes} {exit : UInt32} {v : View}

-- As in Lib.Reading the journal need not be a key in the object map.
-- The two file assumptions concern only loads exercised after the journal.
def Reading (dir : UInt32) (t : Trace) (raw : Bytes) (f : Probe.Files) :=
  ∀ get suffix result, t = get ++ suffix →
    Script.Runs ((Probe.get "journal").run dir) get result → Probe.Walk dir suffix →
    result = .ok (some raw) ∧ Probe.Stable dir f suffix ∧ Probe.Available dir f suffix

theorem no_bad {rs} (checked : audit rs = true) (bad : WireCache.Bad rs) : False := by
  obtain ⟨later,r,prior,rfl,_,no⟩ := bad
  apply no
  induction later with
  | nil => exact (Log.split_row checked).1
  | cons _ _ ih => exact ih (Log.split_row checked).2

theorem cannot_refuse {e} (valid : Valid version) (grow : Extends version.2 g)
    (reads : Reading dir t version.1 g) (failed : WireCache.Unloaded dir t e) : False := by
  obtain ⟨w,ok⟩ := valid
  cases failed.problem with
  | io get | missing get =>
    have bad := (reads _ [] _ (List.append_nil _).symm get .still).1
    cases bad
  | malformed get bad =>
    cases (reads _ [] _ (List.append_nil _).symm get .still).1
    rw [ok.read] at bad
    contradiction
  | decoded get read walk problem =>
    obtain ⟨eq,stable,available⟩ := reads _ _ _ rfl get walk
    cases eq
    cases Except.ok.inj (read.symm.trans ok.read)
    rcases problem with miss | ⟨_,reject⟩
    · obtain ⟨_,_,_,_,before,_,_,_,_,_,_,_,cache,rfl,_,_,_,_,impossible⟩ := miss
      exact impossible g (ok.closed.grow grow)
        (available.within ⟨before,[],by simp,(WireCache.cache_source cache).1,.still⟩)
    · obtain ⟨a,rs,_,_,seed,fields,cache,bad⟩ := reject
      have aligned := Correspondence.complete fields
      rw [List.reverse_reverse rs] at aligned
      exact no_bad ((certificate ok).2.2 g grow a rs seed aligned
        (WireCache.backed cache stable)) bad

def ReplayPoint (dir : UInt32) (loaded done : Trace) :=
  (loaded = done ∧ ∃ e, WireCache.Unloaded dir done e) ∨
    ∃ v, loaded <+: done ∧ WireCache.Loaded dir loaded v

def StaleVersion (dir : UInt32) (loaded done : Trace) (answer : Result Bytes)
    (out : Trace) (exit : UInt32) (version : Version) :=
  ∀ disk, Extends version.2 disk → Reading dir loaded version.1 disk →
    done = loaded ∧ BranchDecision.Rejected answer out exit "conflict" 3

theorem stale_call (writer : Writing.Writer c name id) (valid : hexWord 64 id = true)
    (ne : head name v.log ≠ some id)
    (call : Script.Runs (transact dir (Tx.dispatch c data v)) work answer) :
    work = [] ∧ answer = .error "conflict" := by
  cases writer with
  | init | branch => contradiction
  | edit =>
    simp only [Tx.dispatch,Command.create,Bool.false_eq_true,if_false,Existing.after,
      patch_stale _ _ _ _ valid ne] at call
    cases call
    exact ⟨rfl,rfl⟩
  | merge =>
    simp only [Tx.dispatch,Command.create,Bool.false_eq_true,if_false,Existing.after,
      View.mergeInto,preflight_stale _ _ _ valid ne] at call
    cases call
    exact ⟨rfl,rfl⟩

theorem stale_replay (writer : Writing.Writer c name id) (valid : hexWord 64 id = true)
    (locked : Locked c data name id dir t answer) (sent : Delivered answer out exit) :
    ∃ loaded, ReplayPoint dir loaded t ∧
      ∀ version, Available f name id receipt version → StaleVersion dir loaded t answer out exit version := by
  rcases locked with ⟨e,_,_,_,bad⟩ | ⟨replay,work,v,_,_,_,rfl,source,called,_⟩
  · refine ⟨t,.inl ⟨rfl,e,bad⟩,?_⟩
    rintro version ⟨w,_,ok,_⟩ disk grow reads
    exact False.elim (cannot_refuse (version := version) ⟨w,ok⟩ grow reads bad)
  have old : c.create = false := by cases writer <;> first | rfl | contradiction
  have load := source.2
  rw [if_neg (by simp [old])] at load
  refine ⟨replay,.inr ⟨v,⟨work,rfl⟩,load.1⟩,?_⟩
  obtain ⟨_,_,_,eq,file,read,walk,_⟩ := load.2.2
  rintro version ⟨w,tip,ok,_,_,current,_,diff⟩ disk _ reads
  cases (reads _ _ _ eq file walk).1
  have same := Except.ok.inj (read.symm.trans ok.read)
  have ne : head name v.log ≠ some id := by
    rw [← Wire.head_exact,same,Wire.head_exact,current]
    exact fun h => diff (Option.some.inj h)
  obtain ⟨rfl,error⟩ := stale_call writer valid ne (data := data) called
  exact ⟨List.append_nil _,BranchDecision.rejected sent error (by decide)⟩

theorem cli_stale_after {args} (writer : Writing.Writer c name id)
    (kept : Retained f raw name id receipt) (valid : hexWord 64 id = true)
    (which : route args = some (path,c.words)) (run : Script.Runs (choose args) t exit) :
    ∃ ops answer out, t = ops ++ out ∧ Delivered answer out exit ∧
      (Writing.Early c path ops answer ∨
        ∃ data dir setup under closed loaded, Tx.Attached c path data dir setup ∧
          ops = setup ++ under ++ [(⟨.close,dir,[]⟩,closed)] ∧ ReplayPoint dir loaded under ∧
          ∀ s, Run (raw,f) s → StaleVersion dir loaded under answer out exit s.1 ∧
            StaleVersion dir loaded under answer out exit s.2) := by
  obtain ⟨ops,out,answer,rfl,result,sent⟩ := cli_write writer which run
  refine ⟨ops,answer,out,rfl,sent,?_⟩
  rcases result with ⟨_,early⟩ | ⟨_,_,_,_,_,rfl,attached,_,locked⟩
  · exact .inl early
  obtain ⟨loaded,point,test⟩ := stale_replay (f := f) (receipt := receipt) writer valid locked sent
  exact .inr ⟨_,_,_,_,_,loaded,attached,rfl,point,
    fun s later => ⟨test _ (kept s later).1,test _ (kept s later).2⟩⟩

end Tig.Power
