import BranchDecision

namespace Tig
open Numbered

theorem Script.Runs.followed {α β} {p : Script α} {k : α → Script β} {t u x y}
    (h : Script.Runs p t x) (rest : Script.Runs (k x) u y) :
    Script.Runs (p >>= k) (t ++ u) y := by
  induction h with
  | done => exact rest
  | ask _ ih => exact .ask (ih rest)

namespace Existing
open BranchDecision

-- Keep the observation fixed before quantifying over later images.
def Attempt (c : Command) (data : Bytes) (dir : UInt32) (t : Trace)
    (answer : Result Bytes) (u : Trace) (exit : UInt32) :=
  (∃ e, WireCache.Unloaded dir t e ∧ Rejected answer u exit e 1 ∧
    ∀ f j, Recoverable f j → f "journal" = some (journalBytes j) → Probe.Reads dir f t → False) ∨
  ∃ v replay work, t = replay ++ work ∧
    Script.Runs (openView.run dir) replay (.ok v) ∧ WireCache.Loaded dir replay v ∧
    Script.Runs (transact dir (after c data v)) work answer

theorem returned {c : Command} {args path t exit} (old : c.create = false)
    (skip : c.consumes = false) (which : route args = some (path,c.words))
    (run : Script.Runs (choose args) t exit) :
    ∃ answer u, Delivered answer u exit ∧
    ((∃ e pre, t = pre ++ u ∧ Denied path false pre e ∧ Rejected answer u exit e 1) ∨
     ∃ dir opening lock ops closed, directoryPath path ∧ OpenedDir path false dir opening ∧
      Reply.errno lock = 0 ∧
      t = opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ ops ++ [(⟨.close,dir,[]⟩,closed)] ++ u ∧
      Attempt c [] dir ops answer u exit) := by
  obtain ⟨_,u,a,rfl,db,sent⟩ := Command.finished which run
  refine ⟨a,u,sent,?_⟩
  cases db with
  | stdin takes => rw [skip] at takes; contradiction
  | attach stdin _ bad =>
    simp [Command.Input,skip] at stdin
    rw [old] at bad
    exact .inl ⟨_,_,by simp [stdin.2],bad,BranchDecision.rejected sent rfl (access_exit bad.reason)⟩
  | @locked data input dir opening lock parent before rest closed action answer
      stdin valid opened good sync read _ last _ =>
    simp [Command.Input,skip] at stdin
    obtain ⟨rfl,rfl⟩ := stdin
    rw [old] at opened
    simp [old] at sync
    subst parent
    refine .inr ⟨dir,opening,lock,before ++ rest,closed,valid,opened,good,
      by simp [List.append_assoc],?_⟩
    rw [split c old] at read
    rcases Probe.split_any read with ⟨e,rfl,failed⟩ | ⟨v,replay,work,rfl,first,second⟩
    · cases last
      rw [List.append_nil]
      have bad := WireCache.load_failure failed
      exact .inl ⟨e,bad,BranchDecision.rejected sent rfl (TraceFailure.opening bad.problem).2,
        fun _ _ recover file reads => WireCache.cannot_refuse recover file reads bad⟩
    · exact .inr ⟨v,replay,work ++ rest,List.append_assoc _ _ _,first,WireCache.loaded first,
        Script.Runs.followed (k := finish dir) second last⟩
end Existing

namespace BranchDecision
open WireIndex WireFrame Publication
variable {name id : String} {dir : UInt32} {t u : Trace} {answer : Result Bytes} {exit : UInt32}

theorem dispatch {v}
    (run : Script.Runs (transact dir (Existing.after (.branch name id) [] v)) t answer) :
    (∃ e, answer = .error e ∧ Refused dir v [] (row name id) none t e ∧ NoInstall t) ∨
    ∃ work rest p, t = work ++ rest ∧ Approved dir v [] (row name id) none work p ∧
      Recording.Outcome p dir rest answer := by
  obtain ⟨_,_,_,rfl,h,last⟩ := Writing.completed (writer := fork v name id) run
  rcases Publication.returned (row := row name id) (by decide) h last with
    ⟨e,_,no,rfl,err,safe⟩ | ⟨p,_,yes,done⟩
  · rw [List.append_nil] at safe ⊢
    exact .inl ⟨e,err,no,safe⟩
  · exact .inr ⟨_,_,p,rfl,yes,done⟩

theorem cli {args path} (which : route args = some (path,Command.words (.branch name id)))
    (run : Script.Runs (choose args) t exit) :
    ∃ answer u, Delivered answer u exit ∧
    ((∃ e pre, t = pre ++ u ∧ Denied path false pre e ∧ Rejected answer u exit e 1) ∨
     ∃ dir opening lock ops closed, directoryPath path ∧ OpenedDir path false dir opening ∧
      Reply.errno lock = 0 ∧
      t = opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ ops ++ [(⟨.close,dir,[]⟩,closed)] ++ u ∧
      ((∃ e, WireCache.Unloaded dir ops e ∧ Rejected answer u exit e 1 ∧
         ∀ f j, Recoverable f j → f "journal" = some (journalBytes j) → Probe.Reads dir f ops → False) ∨
       ∃ v replay work, ops = replay ++ work ∧ WireCache.Loaded dir replay v ∧
         Stage dir v name id work answer u exit)) := by
  obtain ⟨a,out,sent,db⟩ := Existing.returned rfl rfl which run
  refine ⟨a,out,sent,?_⟩
  rcases db with bad | ⟨d,o,l,ops,cl,valid,opened,lock,eq,h⟩
  · exact .inl bad
  refine .inr ⟨d,o,l,ops,cl,valid,opened,lock,eq,?_⟩
  rcases h with bad | ⟨v,replay,work,eq,_,loaded,ran⟩
  · exact .inl bad
  · exact .inr ⟨v,replay,work,eq,loaded,stage loaded ran sent⟩

theorem seen_live {v} (h : live v id) : seen v.log id = true := by
  change seen (Numbered.history v.rows.reverse) id = true
  unfold live Existing.events Listed at h
  rw [List.map_reverse,List.mem_reverse] at h
  generalize v.rows.reverse = rows at *
  induction rows with
  | nil => contradiction
  | cons b bs ih =>
    change utf8 id ∈ utf8 b.1.next :: _ at h
    change ((b.1.next == id) || seen (Numbered.history bs) id) = true
    rcases List.mem_cons.mp h with eq | tail
    · rw [utf8_injective eq]; simp
    · rw [ih tail]; simp

-- The loser may use an independently numbered replay. It need only
-- have read the winner's journal bytes and a readable published ID.
theorem after {front rows stamp a rs b r winner fd first} {v : View}
    (writtenBy : Extended front rows stamp a rs b r (row name winner) fd [] first)
    (valid : validRef name = true) (pub : Listed (utf8 id) (written rows).reverse)
    (read : readLog (kept front (row name winner) stamp ++
      (frame "" ++ frame ((row name winner).seal stamp))) = .ok (v.rows.map Prod.fst))
    (h : Stage dir v name id t answer u exit)
    {f} (closed : ClosedLog f v.log) (files : Probe.Available dir f t) :
    Probe.Walk dir t ∧ NoInstall t ∧ Rejected answer u exit "conflict" 3 := by
  have eq := Except.ok.inj (read.symm.trans writtenBy.read)
  have events : Existing.events v = written (rows ++ [row name winner]) := by
    rw [Existing.events,List.map_reverse,eq]; rfl
  have busy : Existing.latest v name ≠ [] := by
    rw [Existing.latest,events,writtenBy.tips,if_pos (show utf8 name = utf8 (row name winner).name from rfl)]
    exact writtenBy.present
  have present : live v id := by
    rw [live,events]
    simp only [Listed,written,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,Correspondence.sequence,List.map_append,List.mem_append]
    exact .inl pub
  exact taken valid busy h (closed.published (seen_live present)) files

end BranchDecision
end Tig
