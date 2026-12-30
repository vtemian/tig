import Kernel

namespace Tig

-- One typed snapshot ID always decodes to the same first parent. This is
-- an assumption about the authenticated objects, not a hash theorem.
def Immutable (j : Journal) : Prop :=
  ∀ a ∈ j, ∀ b ∈ j, a.next = b.next → a.first = b.first

-- Number each ID by its first chronological publication. A branch or a
-- repeated edit on another ref must not change this number.
def rank : Journal → String → Nat
  | [], _ => 0
  | e :: j, id =>
    if seen j id then rank j id else if e.next == id then j.length + 1 else 0

private theorem bound (j : Journal) (id : String) : rank j id ≤ j.length := by
  induction j with
  | nil => simp [rank]
  | cons e j ih =>
    simp only [rank, List.length_cons]
    split
    · omega
    · split <;> omega

private theorem stable {j : Journal} {e : Event} (mem : e ∈ j) (later : Event) :
    rank (later :: j) e.next = rank j e.next := by
  have found : seen j e.next = true := List.any_eq_true.mpr ⟨e, mem, by simp⟩
  simp [rank, found]

private theorem headSeen {name id : String} {j : Journal} (h : head name j = some id) :
    seen j id = true := by
  induction j with
  | nil => simp [head] at h
  | cons e j ih =>
    unfold head at h
    split at h
    · simp [seen, Option.some.inj h]
    · simp [seen, show j.any (·.next == id) = true from ih h]

private theorem parentSeen {j : Journal} {e : Event} {id : String}
    (ok : check j e none = .accept) (p : e.first = some id)
    (fresh : seen j e.next = false) : seen j id = true := by
  obtain ⟨cas, _, shape⟩ := (authorized ..).mp ok
  have tip := eq_of_beq cas
  cases j with
  | nil => simp [valid, eligible, p] at shape
  | cons last past =>
    cases h : e.expected with
    | none => simp [valid, eligible, h, fresh] at shape
    | some old =>
      have current := tip.trans h
      rw [Option.some.inj (p.symm.trans (parent ok current))]
      exact headSeen current

theorem earlier {j : Journal} (ok : replay j = true) (imm : Immutable j)
    {e : Event} (mem : e ∈ j) {id : String} (p : e.first = some id) :
    seen j id = true ∧ rank j id < rank j e.next := by
  induction j generalizing e with
  | nil => simp at mem
  | cons last past ih =>
    have step := Bool.and_eq_true_iff.mp ok
    have old : Immutable past := fun a ha b hb =>
      imm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have carry : ∀ a ∈ past, a.first = some id →
        seen (last :: past) id = true ∧ rank (last :: past) id < rank (last :: past) a.next := by
      intro a ha link
      obtain ⟨found, prior⟩ := ih step.1 old ha link
      rw [stable ha]
      exact ⟨by simp [seen, show past.any (·.next == id) = true from found],
        by simpa [rank, found] using prior⟩
    rcases List.mem_cons.mp mem with eq | ha
    · subst e
      cases h : seen past last.next with
      | true =>
        obtain ⟨a, ha, same⟩ := List.any_eq_true.mp h
        have eq := eq_of_beq same
        have link := imm a (List.mem_cons_of_mem _ ha) last (by simp) eq
        rw [← eq]
        exact carry a ha (link.trans p)
      | false =>
        have found := parentSeen (eq_of_beq step.2) p h
        exact ⟨by simp [seen, show past.any (·.next == id) = true from found],
          by simpa [rank, h, found] using Nat.lt_succ_of_le (bound past id)⟩
    · exact carry e ha p

-- After a successful update, every later retry of that expected ID on
-- the same ref conflicts, even after merges, crashes and content restoration.
theorem superseded {j k : Journal} {ack retry : Event} {g guard disk old}
    (ok : replay j = true) (win : check j ack g = .accept)
    (updateID : ack.expected = some old) (runs : Runs (restart j ack g .synced disk) k)
    (imm : Immutable k) (same : retry.name = ack.name) (staleID : retry.expected = some old) :
    check k retry guard = .conflict := by
  rw [receipt win] at runs
  obtain ⟨mem, validLog, tip, current, chain⟩ := retention runs (accepted win ok)
  have link := parent win ((eq_of_beq ((authorized ..).mp win).1).trans updateID)
  have strict := (earlier validLog imm mem link).2
  have grows : ∀ x, Chain k ack.next x → rank k ack.next ≤ rank k x := by
    intro x h
    induction h with
    | here => exact Nat.le_refl _
    | extend _ edge first ih => exact Nat.le_trans ih (Nat.le_of_lt (earlier validLog imm edge first).2)
  have diff : tip ≠ old := by
    have lt := Nat.lt_of_lt_of_le strict (grows tip chain)
    intro eq
    rw [eq] at lt
    exact (Nat.lt_irrefl _) lt
  exact stale (by simp [same, current, staleID, diff])

end Tig

#print axioms Tig.recoveredReceipt
#print axioms Tig.superseded
