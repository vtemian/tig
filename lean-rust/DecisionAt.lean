import ReopenedFiles

namespace Tig.Preflight
open Numbered WireFrame WireIndex

inductive Changing : Command → String → String → Prop where
  | edit {op name id} : Changing (.edit op name id) name id
  | merge {name id other g} : Changing (.merge name id other g) name id

def Decision (name id : String) (rows : List Row) (work : Trace) (answer : Result Bytes)
    (out : Trace) (exit : UInt32) :=
  let latest := lastID (utf8 name) [] (written rows).reverse
  (hexWord 64 id = true ∧ latest = utf8 id) ∨
    (work = [] ∧
     ((hexWord 64 id = false ∧ BranchDecision.Rejected answer out exit "invalid expected ID" 1) ∨
      (hexWord 64 id = true ∧ latest ≠ utf8 id ∧ BranchDecision.Rejected answer out exit "conflict" 3)))

variable {c : Command} {data : Bytes} {dir : UInt32} {v : View} {name id : String}
  {work out : Trace} {answer : Result Bytes} {exit : UInt32}

theorem invalid (change : Changing c name id) (bad : hexWord 64 id = false)
    (call : Script.Runs (transact dir (Existing.after c data v)) work answer) :
    work = [] ∧ answer = .error "invalid expected ID" := by
  have stop : v.expect name id = .fail "invalid expected ID" := by simp [View.expect,bad]
  cases change with
  | edit => rw [Existing.after,View.patch,stop] at call; cases call; exact ⟨rfl,rfl⟩
  | merge => rw [Existing.after,View.mergeInto,stop] at call; cases call; exact ⟨rfl,rfl⟩

theorem decision_at (change : Changing c name id)
    (call : Script.Runs (transact dir (Existing.after c data v)) work answer)
    (sent : Delivered answer out exit) :
    Decision name id (v.rows.map Prod.fst) work answer out exit := by
  by_cases valid : hexWord 64 id = true
  · by_cases same : lastID (utf8 name) [] (written (v.rows.map Prod.fst)).reverse = utf8 id
    · exact .inl ⟨valid,same⟩
    have ne : head name v.log ≠ some id := by
      intro eq
      rw [written,← List.map_reverse,WireReply.last_view,
        show Numbered.history v.rows.reverse = v.log from rfl,eq] at same
      exact same rfl
    have writer : Writing.Writer c name id := by cases change <;> constructor
    have old : c.create = false := by cases change <;> rfl
    have run : Script.Runs (transact dir (Tx.dispatch c data v)) work answer := by
      rw [Tx.dispatch,if_neg (by simp [old])]
      exact call
    obtain ⟨stopped,error⟩ := Power.stale_call writer valid ne run
    exact .inr ⟨stopped,.inr ⟨valid,same,BranchDecision.rejected sent error (by decide)⟩⟩
  · have bad := Bool.eq_false_iff.mpr valid
    obtain ⟨stopped,error⟩ := invalid change bad call
    exact .inr ⟨stopped,.inl ⟨bad,BranchDecision.rejected sent error (by decide)⟩⟩

-- The two processes communicate only through bytes. Their dictionaries,
-- the objects they cached and the descriptor numbers need not agree.
theorem conflict_after {front rows stamp source rs final entry} {row : Row} {fd batch review raw later get} (valid : hexWord 64 row.expected = true)
    (winner : Extended front rows stamp source rs final entry row fd batch review)
    (_observed : Script.Runs ((Probe.get "journal").run dir) get (.ok (some raw)))
    (decode : readLog raw = .ok later)
    (bytes : raw = kept front row stamp ++ (frame "" ++ frame (row.seal stamp)))
    (loser : Decision row.name row.expected later work answer out exit) :
    work = [] ∧ BranchDecision.Rejected answer out exit "conflict" 3 := by
  rw [bytes,winner.read] at decode
  cases decode
  rcases loser with ⟨_,same⟩ | ⟨stop,⟨bad,_⟩ | ⟨_,_,rejected⟩⟩
  · rw [winner.tips,if_pos rfl] at same
    exact False.elim (winner.changed same.symm)
  · rw [valid] at bad; contradiction
  · exact ⟨stop,rejected⟩

theorem consecutive {front rows stamp source rs final entry} {row : Row} {fd batch review replay}
    (valid : hexWord 64 row.expected = true)
    (winner : Extended front rows stamp source rs final entry row fd batch review)
    (change : Changing c row.name row.expected)
    (loaded : WireCache.Loaded dir replay v)
    (observed : ∀ get suffix raw, replay = get ++ suffix →
      Script.Runs ((Probe.get "journal").run dir) get (.ok (some raw)) → Probe.Walk dir suffix →
      raw = kept front row stamp ++ (frame "" ++ frame (row.seal stamp)))
    (call : Script.Runs (transact dir (Existing.after c data v)) work answer)
    (sent : Delivered answer out exit) :
    work = [] ∧ BranchDecision.Rejected answer out exit "conflict" 3 := by
  obtain ⟨_,_,_,eq,file,read,walk,_⟩ := loaded
  exact conflict_after valid winner file read (observed _ _ _ eq file walk)
    (decision_at change call sent)

end Tig.Preflight
