import Choices
import Receipts

namespace Tig.Numbered.RefReplay
open Log

-- Numeric model of the predicate used by decideWrite, with the guard
-- already included in the clean bit.
def publish (current expected : Nat) (clean : Bool) :=
  if current == expected && clean then 1 else 0

def updated (current expected next : Nat) (clean : Bool) :=
  if publish current expected clean = 1 then next else current

theorem accepts (actual expected : Nat) (guard valid : Bool) :
    publish actual expected (guard && valid) = 1 ↔
      decideWrite (actual == expected) guard valid = .accept := by
  rw [authorized]
  simp [publish]

theorem guard_matches {guard next : Bytes}
    (ok : (guard.isEmpty || guard == next) = true) : guard = [] ∨ guard = next := by
  simpa using ok

theorem stale {current expected} (different : current ≠ expected) (clean) :
    publish current expected clean = 0 := by simp [publish,different]

theorem dirty (current expected) : publish current expected false = 0 := by simp [publish]

theorem ref_labels (current expected clean) :
    publish current expected clean = publish (Choices.label expected current) 0 clean := by
  by_cases h : current = expected <;> simp [publish,Choices.label,h]

theorem competition {old next} (other) (fresh : old ≠ next) :
    updated old old next true = next ∧ publish (updated old old next true) old true = 0 ∧
      updated (updated old old next true) old other true = next := by
  simp [updated,publish,Ne.symm fresh]

def insert (occupied identical : Bool) :=
  match reserve occupied identical with
  | .insert => 2
  | .reuse => 1
  | .reject => 0

def installed (occupied : Bool) (old new : Nat) :=
  if insert occupied (old == new) = 2 then new else old

theorem occupied (identical) : insert true identical ≠ 2 := by cases identical <;> decide

theorem immutable (old new) : installed true old new = old := by simp [installed,occupied]

-- The policy can impose additional properties on a publication, e.g.
-- first parentage. Replay itself uses only the expectations.
def Valid (legal : Change → Prop) : List Change → Prop
  | [] => True
  | e::past => tip past = e.1 ∧ legal e ∧ Valid legal past

def replay : List Change → Option Nat
  | [] => some 0
  | e::past => (replay past).bind fun n => if publish n e.1 true = 1 then some e.2 else none

inductive Chain (legal : Change → Prop) (ack : Nat) : Nat → Prop where
  | origin : Chain legal ack ack
  | follow {previous e} : previous = Prod.fst e → legal e → Chain legal ack previous →
      Chain legal ack e.2

variable {legal : Change → Prop} {past lost kept : List Change} {e : Change}

theorem commit (ok : Valid legal past) (allowed : legal e)
    (accepted : publish (tip past) e.1 true = 1) : Valid legal (e::past) := by
  exact ⟨by simpa [publish] using accepted,allowed,ok⟩

theorem acknowledged (past future : List Change) (e : Change) : e ∈ future ++ (e::past) :=
  List.mem_append_right _ (.head _)

theorem recovery (ok : Valid legal past) : replay past = some (tip past) := by
  induction past with
  | nil => rfl
  | cons e past ih =>
    rw [replay,ih ok.2.2,ok.1]
    simp [publish,tip]

theorem prefix_valid (ok : Valid legal (lost ++ kept)) : Valid legal kept := by
  induction lost with
  | nil => exact ok
  | cons _ _ ih => exact ih ok.2.2

theorem crash (ok : Valid legal (lost ++ kept)) : replay kept = some (tip kept) :=
  recovery (prefix_valid ok)

theorem reject_gap (ok : Valid legal past) (gap : tip past ≠ e.1) : replay (e::past) = none := by
  simp [replay,recovery ok,stale gap]

theorem ancestry {future} (ok : Valid legal (future ++ (e::past))) :
    Chain legal e.2 (tip (future ++ (e::past))) := by
  induction future with
  | nil => exact .origin
  | cons x xs ih => exact .follow ok.1 ok.2.1 (ih ok.2.2)

theorem legal_rows {table past} (ok : Log.Valid table past) : Valid (Legal table) past := by
  induction past with
  | nil => trivial
  | cons _ _ ih => exact ⟨ok.1,ok.2.1,ih ok.2.2⟩

theorem refinement {table rows tail ids} (bound : Bound table rows)
    (ok : Log.recover tail rows ids = true) (name) :
    replay (project name rows) = some (latest name rows) := by
  rw [recovery (legal_rows (Log.valid name bound (Log.checked.mp ok).1)),projected]

-- A second writer with the same expectation is rejected even when
-- the first did not receive its receipt.
theorem retry {c hash d new r guard} (step : Disk.Proposed c hash d new r guard)
    (s : Entry) (name : s.name = r.name) (same : s.expected = r.expected) (other) :
    evaluate (Disk.durable d new r).marker s (observe s (r::d.rows)) other = 2 := by
  have fresh := (Log.snapshot (Log.accepted step.accepted).2.2.1).2.2.1
  apply Log.stale
  simpa [observe,latest,name,same] using Ne.symm fresh

theorem post_crash {c hash d r start final ids} (good : Disk.Consistent c hash d)
    (ack : Disk.Outcome c hash d r true start) (later : Disk.Trace c hash start final)
    (exactIDs : Disk.Exact c final.db ids) (name) :
    replay (project name final.rows) = some (latest name final.rows) ∧
    Disk.Path c final.db r.next (latest r.name final.rows) := by
  have survived := Disk.survived good ack later exactIDs
  cases ack with
  | applied proposal =>
    have ready := (Disk.keep (Disk.commit good proposal) (r := r) (.head _) later).1
    exact ⟨refinement ready.1.bound survived.1.2 name,survived.2.2.2⟩

end Tig.Numbered.RefReplay
