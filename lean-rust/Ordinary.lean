import Refusal
import PatchErrors

namespace Tig

-- An ordinary operation may fail, but can never manufacture the two
-- reserved CLI diagnostics. This includes malformed and untrusted bytes.
def Ordinary {α} (r : Result α) := ∀ e, r = .error e → status e = 1

namespace Ordinary
variable {α β : Type}

theorem ok {a : α} : Ordinary (.ok a) := by intro e bad; contradiction

theorem err {e : String} (why : status e = 1) : Ordinary (α := α) (.error e) := by
  intro _ eq
  cases eq
  exact why

theorem bind {x : Result α} {k : α → Result β} (hx : Ordinary x)
    (tail : ∀ a, Ordinary (k a)) : Ordinary (x >>= k) := by
  cases x with
  | error => exact fun e h => hx e (by cases h; rfl)
  | ok a => exact tail a

theorem mapM {xs : List α} {k : α → Result β} (h : ∀ a, Ordinary (k a)) :
    Ordinary (xs.mapM k) := by
  induction xs with
  | nil => exact ok
  | cons a xs ih =>
    rw [List.mapM_cons]
    exact bind (h a) (fun _ => bind ih fun _ => ok)

theorem noConflict {r : Result α} (h : Ordinary r) : r ≠ .error "conflict" := by
  intro bad
  have wrong := h _ bad
  contradiction

theorem thrown {e : String} {k : α → Result β} :
    (throw e >>= k) = .error e := rfl

theorem field (xs : Bytes) : Ordinary (text xs) := by
  unfold text
  cases h : splitField xs with
  | error =>
    simp only [splitField] at h
    split at h <;> cases h
    exact err (by decide)
  | ok pair =>
    rcases pair with ⟨bs,rest⟩
    simp only
    repeat' split
    all_goals first | exact ok | exact err (by decide)

theorem entry (root : Bool) (prev k v) : Ordinary (entryCheck root prev k v) := by
  unfold entryCheck
  repeat' split
  all_goals first | exact ok | exact err (by decide)

theorem pairs (root : Bool) (prev data fuel) : Ordinary (readPairs root prev data fuel) := by
  induction fuel generalizing prev data with
  | zero => rw [readPairs]; exact err (by decide)
  | succ n ih =>
    rw [readPairs]
    split
    · exact ok
    · apply bind (field _)
      rintro ⟨k,tail⟩
      apply bind (field _)
      rintro ⟨v,rest⟩
      exact bind (entry _ _ _ _) fun _ => bind (ih _ _) fun _ => ok

theorem tag {kind data} (why : status ("expected " ++ kind) = 1) :
    Ordinary (strip kind data) := by
  simp only [strip]
  split
  · exact ok
  · exact err why

theorem bucket (data slot) : Ordinary (readBucket data slot) := by
  unfold readBucket
  apply bind (tag (by decide))
  intro body
  apply bind (pairs _ _ _ _)
  intro items
  simp only [pure_bind,thrown]
  split
  · exact err (by decide)
  · split
    · exact err (by decide)
    · exact ok

theorem snapshot (data) : Ordinary (readSnapshot data) := by
  unfold readSnapshot
  apply bind (tag (by decide))
  intro body
  apply bind (field _)
  rintro ⟨x,tail⟩
  apply bind (field _)
  rintro ⟨y,rest⟩
  simp only [pure_bind,thrown]
  split
  · exact err (by decide)
  · exact bind (pairs _ _ _ _) fun _ => ok

theorem stampOK (prev r s) : Ordinary (verifyRow prev r s) := by
  unfold verifyRow
  repeat' split
  all_goals first | exact ok | exact err (by decide)

theorem rows (prior data fuel) : Ordinary (readRows prior data fuel) := by
  induction fuel generalizing prior data with
  | zero => rw [readRows]; exact err (by decide)
  | succ n ih =>
    rw [readRows]
    apply bind (field _)
    rintro ⟨name,tail⟩
    simp only [pure_bind,thrown]
    split
    · apply bind (field _)
      rintro ⟨last,rest⟩
      simp only
      repeat' split
      all_goals first | exact ok | exact err (by decide)
    · apply bind (field _)
      rintro ⟨expected,tail⟩
      apply bind (field _)
      rintro ⟨next,tail⟩
      apply bind (field _)
      rintro ⟨stamp,tail⟩
      exact bind (stampOK _ _ _) fun _ => bind (ih _ _) fun _ => ok

theorem journal (data) : Ordinary (readLog data) := by
  simp only [readLog]
  repeat' split
  all_goals first | exact rows _ _ _ | exact err (by decide)

theorem parse (cmd : EditCommand) (data) : Ordinary (cmd.parse data) := by
  cases cmd with
  | put | rm => exact ok
  | snapshot =>
    intro e bad
    rcases patch_error bad with rfl | rfl <;> decide

theorem digest (key data) : Ordinary (verified key data) := by
  unfold verified
  split
  · exact ok
  · exact err (by decide)

theorem reserveFileErrors (prior data batch key) : Ordinary (reserveFile prior data batch key) := by
  cases prior with
  | none => exact ok
  | some old =>
    simp only [reserveFile,pure_bind]
    apply bind (digest _ _)
    intro _
    split <;> first | exact ok | exact err (by decide)

theorem source (tree inputs tag) : Ordinary (original tree inputs tag) := by
  unfold original
  split
  · split
    · exact bind (digest _ _) fun _ => bucket _ _
    · exact err (by decide)
  · exact ok

theorem changes (xs edits) : Ordinary (applyChanges xs edits) := by
  induction edits generalizing xs with
  | nil => exact ok
  | cons pair tail ih =>
    rcases pair with ⟨k,v⟩
    rw [applyChanges]
    split
    · exact err (by decide)
    · exact ih _

theorem rebuildErrors (tree inputs edits) : Ordinary (rebuild tree inputs edits) := by
  simp only [rebuild,pure_bind,thrown]
  split
  · exact err (by decide)
  · apply bind
    · exact mapM fun _ => bind (source _ _ _) fun _ => ok
    · exact fun _ => mapM fun _ => bind (changes _ _) fun _ => ok

end Ordinary
end Tig
