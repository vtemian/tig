import Canonical

namespace Tig

private theorem next_ok {α β : Type} {x : Result α} {k : α → Result β} {v : β}
    (ok : (x >>= k) = .ok v) : ∃ a, x = .ok a ∧ k a = .ok v := by
  cases x with
  | error e => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private theorem footer_empty {s : String} (h : s.isEmpty = true) : s = "" := by
  obtain ⟨_ | ⟨c,cs⟩⟩ := s
  · rfl
  · have size := congrArg String.Pos.byteIdx (eq_of_beq (show (String.mk (c :: cs)).endPos == (0 : String.Pos) from h))
    change String.utf8ByteSize.go cs + c.utf8Size = 0 at size
    have := c.utf8Size_pos
    omega

-- The footer must repeat the final seal and no bytes can follow it.
theorem rows_canonical {p : String} {xs : Bytes} {n : Nat} {rs : List Row}
    (ok : readRows p xs n = .ok rs) :
    xs = encodeRows p rs ∧ (rs = [] → p.isEmpty = false) := by
  induction n generalizing p xs rs with
  | zero => simp [readRows] at ok
  | succ n ih =>
    rw [readRows] at ok
    obtain ⟨⟨name, a⟩, hn, ok⟩ := next_ok ok
    dsimp only at ok
    split at ok
    · next empty =>
      obtain ⟨⟨last, rest⟩, hl, ok⟩ := next_ok ok
      dsimp only at ok
      split at ok
      · contradiction
      · next stop =>
        simp only [pure_bind] at ok
        split at ok
        · contradiction
        · next valid =>
          simp at stop valid
          cases ok
          simp [text_inverse hn, text_inverse hl, stop, valid, footer_empty empty, encodeRows]
    · simp only [pure_bind] at ok
      obtain ⟨⟨expected, b⟩, he, ok⟩ := next_ok ok
      obtain ⟨⟨next, c⟩, hx, ok⟩ := next_ok ok
      obtain ⟨⟨stamp, tail⟩, hs, ok⟩ := next_ok ok
      obtain ⟨⟨⟩, verified, ok⟩ := next_ok ok
      obtain ⟨more, read, ok⟩ := next_ok ok
      have bound := (seal_bound verified).2.2
      have encoded := (ih read).1
      dsimp only at hx hs bound encoded
      cases ok
      simp [text_inverse hn, text_inverse he, text_inverse hx, text_inverse hs,
            encoded, bound, encodeRows, Row.command, List.append_assoc]

theorem rows_inverse {p : String} {xs : Bytes} {n : Nat} {rs : List Row}
    (ok : readRows p xs n = .ok rs) : xs = encodeRows p rs :=
  (rows_canonical ok).1

theorem log_canonical {xs : Bytes} {rs : List Row} (ok : readLog xs = .ok rs) :
    xs = encodeLog rs ∧ rs ≠ [] := by
  unfold readLog at ok
  dsimp only at ok
  split at ok
  · contradiction
  · next header =>
    split at ok
    · contradiction
    · simp at header
      obtain ⟨tail, present⟩ := rows_canonical ok
      constructor
      · have parts := List.take_append_drop magic.length xs
        rw [header, tail] at parts
        exact parts.symm
      · intro empty
        have := present empty
        contradiction

theorem log_inverse {xs : Bytes} {rs : List Row} (ok : readLog xs = .ok rs) :
    xs = encodeLog rs :=
  (log_canonical ok).1

end Tig
