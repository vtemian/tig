import Granted

namespace Tig.Numbered.Disk

-- The atomicity assumption in proofs/Crash.antt. Before publication
-- there is no receipt. A published row can also lose its response.
inductive Outcome (c : Graph.Codec) (hash : Seal) (d : Image) (e : Entry) :
    Bool → Image → Prop where
  | unchanged : Outcome c hash d e false d
  | applied {new g} : Proposed c hash d new e g → (ack : Bool) →
      Outcome c hash d e ack (durable d new e)

inductive Trace (c : Graph.Codec) (hash : Seal) (start : Image) : Image → Prop where
  | stop : Trace c hash start start
  | more {d final e ack} : Trace c hash start d → Outcome c hash d e ack final →
      Trace c hash start final

theorem keep {c hash start final r} (ready : Ready c hash start) (atStart : r ∈ start.rows)
    (later : Trace c hash start final) :
    Ready c hash final ∧ Graph.Grows start.db final.db ∧ r ∈ final.rows := by
  induction later with
  | stop => exact ⟨ready,fun _ _ => rfl,atStart⟩
  | more _ step ih =>
    cases step with
    | unchanged => exact ih
    | applied proposal =>
      have grew := (Graph.batch proposal.writes ih.1.1.well).2
      refine ⟨commit ih.1.1 proposal,fun i occupied => ?_,.tail _ ih.2.2⟩
      have stable := ih.2.1 i occupied
      exact (grew i (stable ▸ occupied)).trans stable

inductive Path (c : Graph.Codec) (db : Graph.Db) (id : Nat) : Nat → Prop where
  | origin : Path c db id id
  | follow {previous next} : Path c db id previous →
      Log.Legal (target c db) (previous,next) → Path c db id next

theorem chain {c db r rs} (mem : r ∈ rs) (bound : Log.Bound (target c db) rs)
    (ok : audit rs = true) : Path c db r.next (latest r.name rs) := by
  induction rs with
  | nil => contradiction
  | cons e rs ih =>
    obtain ⟨step,past⟩ := Log.split_row ok
    rcases List.mem_cons.mp mem with rfl | earlier
    · simp [latest,Path.origin]
    · have before := ih earlier (fun x h => bound x (.tail _ h)) past
      rw [latest]
      split
      · next same =>
        have facts := Log.accepted step
        have head : latest r.name rs = e.expected := by
          rw [beq_iff_eq.mp same]
          exact facts.1
        rw [head] at before
        exact .follow before (Log.legal (bound e (.head _)) facts.2.2.1)
      · exact before

theorem survived {c hash d r start final ids} (good : Consistent c hash d)
    (ack : Outcome c hash d r true start) (later : Trace c hash start final)
    (exactIDs : Exact c final.db ids) :
    Passes c final ids ∧ r ∈ final.rows ∧ Graph.Grows start.db final.db ∧
    Path c final.db r.next (latest r.name final.rows) := by
  cases ack with
  | applied proposal =>
    obtain ⟨ready,grows,mem⟩ := keep (commit good proposal) (r := r) (.head _) later
    exact ⟨restart ready exactIDs,mem,grows,chain mem ready.1.bound ready.1.replay⟩

-- Use the same batch decision as the planner for the acknowledged step.
theorem retained {c hash d r new g xs final ids} (good : Consistent c hash d)
    (made : Grant.Prepared c d.db xs new) (decoded : target c new r.next = Log.target r)
    (computed : r.calculated = digest hash r) (ok : Permit.authorize d.rows r g xs = 1)
    (later : Trace c hash (durable d new r) final) (exactIDs : Exact c final.db ids) :
    Passes c final ids ∧ r ∈ final.rows ∧ Graph.Grows new final.db ∧
    Path c final.db r.next (latest r.name final.rows) := by
  have p := Grant.proposal made decoded computed ((Grant.authorize_eq good.tail r g xs).trans ok)
  exact survived good (.applied p true) later exactIDs

end Tig.Numbered.Disk
