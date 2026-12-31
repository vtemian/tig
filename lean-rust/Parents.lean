import ThreeWay

namespace Tig

def Consistent (j : Journal) :=
  ∀ a ∈ j, ∀ b ∈ j, a.next = b.next → parents a = parents b

theorem decoded_parents {f v} (read : Probe.inspect f openView = .ok v) : Consistent v.log := by
  have good := (opened read).2.2
  intro a ha b hb eq
  simp only [View.log,events,List.mem_map,List.mem_reverse] at ha hb
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨q,hq,rfl⟩ := hb
  change p.1.next = q.1.next at eq
  have auth := good p hp
  rw [eq] at auth
  simp [parents,bindEvent,Row.attach,auth.same (good q hq)]

private theorem head_in_log {j id ref} (h : head ref j = some id) : seen j id = true := by
  induction j with
  | nil => contradiction
  | cons e j ih =>
    rw [head] at h
    split at h
    · simp [seen,Option.some.inj h]
    · simp [seen,show j.any (·.next == id) = true from ih h]

private theorem introduced {j e id}
    (ok : check j e none = .accept) (novel : seen j e.next = false)
    (edge : id ∈ parents e) : seen j id = true := by
  obtain ⟨cas,_,validity⟩ := (authorized ..).mp ok
  have current := eq_of_beq cas
  cases j with
  | nil =>
    simp [valid,eligible] at validity
    simp [parents,validity] at edge
  | cons x xs =>
    cases prev : e.expected with
    | none => simp [valid,eligible,prev,novel] at validity
    | some old =>
      have tip := current.trans prev
      rcases List.mem_append.mp edge with first | second
      · rw [parent ok tip] at first
        simp at first
        exact first.symm ▸ head_in_log tip
      · cases q : e.second with
        | none => simp [q] at second
        | some other =>
          simp [q] at second
          subst other
          simp [valid,eligible,prev,q] at validity
          exact validity.2.2

-- Both merge edges strictly decrease the first-publication rank.
theorem parents_earlier {j : Journal} (ok : replay j = true) (same : Consistent j)
    {e : Event} (mem : e ∈ j) {id} (edge : id ∈ parents e) :
    seen j id = true ∧ rank j id < rank j e.next := by
  induction j generalizing e with
  | nil => contradiction
  | cons last past ih =>
    obtain ⟨checked,step⟩ := Bool.and_eq_true_iff.mp ok
    have old : Consistent past := fun a ha b hb =>
      same a (.tail _ ha) b (.tail _ hb)
    have carry : ∀ a ∈ past, id ∈ parents a →
        seen (last :: past) id = true ∧ rank (last :: past) id < rank (last :: past) a.next := by
      intro a ha link
      obtain ⟨found,prior⟩ := ih checked old ha link
      have priorID : seen past a.next = true := List.any_eq_true.mpr ⟨a,ha,by simp⟩
      exact ⟨by simp [seen,show past.any (·.next == id) = true from found],
        by simpa [rank,found,priorID] using prior⟩
    rcases List.mem_cons.mp mem with rfl | ha
    · cases h : seen past e.next with
      | true =>
        obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp h
        have eq := eq_of_beq hit
        rw [← same a (.tail _ ha) e (.head _) eq] at edge
        rw [← eq]
        exact carry a ha edge
      | false =>
        have found := introduced (eq_of_beq step) h edge
        have bound (k : Journal) : rank k id ≤ k.length := by
          induction k with
          | nil => simp [rank]
          | cons x xs ih =>
            simp only [rank,List.length_cons]
            split
            · omega
            · split <;> omega
        exact ⟨by simp [seen,show past.any (·.next == id) = true from found],
          by simpa [rank,h,found] using Nat.lt_succ_of_le (bound past)⟩
    · exact carry e ha edge

-- Scanning newest first never needs a second pass. A repeated target
-- can be revisited at its original row, with the same two parents.
private theorem scan {j} (ok : replay j = true) (same : Consistent j) (ids : List String) :
    let result := j.foldl follow ids
    ids ⊆ result ∧ (∀ x ∈ result, x ∈ ids ∨ seen j x = true) ∧
    ∀ e ∈ j, e.next ∈ result → parents e ⊆ result := by
  induction j generalizing ids with
  | nil => exact ⟨.refl _,fun _ h => .inl h,by simp⟩
  | cons e j ih =>
    have step := Bool.and_eq_true_iff.mp ok
    have old : Consistent j := fun a ha b hb => same a (.tail _ ha) b (.tail _ hb)
    obtain ⟨keep,source,done⟩ := ih step.1 old (follow ids e)
    have prior : ids ⊆ follow ids e := by
      intro x mem
      unfold follow
      split <;> simp [mem]
    refine ⟨List.Subset.trans prior keep,?_,?_⟩
    · intro x mem
      rcases source x mem with start | seenX
      · unfold follow at start
        split at start
        · rcases List.mem_append.mp start with par | orig
          · exact .inr (parents_earlier ok same (.head _) par).1
          · exact .inl orig
        · exact .inl start
      · exact .inr (by simp [seen,show j.any (·.next == x) = true from seenX])
    · intro a ha mem
      rcases List.mem_cons.mp ha with rfl | oldRow
      · by_cases present : a.next ∈ ids
        · intro x par
          exact keep (by simp [follow,present,par])
        · rcases source a.next mem with start | earlier
          · simp [follow,present] at start
          · obtain ⟨b,hb,hit⟩ := List.any_eq_true.mp earlier
            have eq := eq_of_beq hit
            rw [← same b (.tail _ hb) a (.head _) eq]
            exact done b hb (eq.symm ▸ mem)
      · exact done a oldRow mem

theorem opened_walk {f v} (read : Probe.inspect f openView = .ok v) (tip : String) :
    closed v.log (walk v.log tip) = true := by
  have h := (scan v.checked (decoded_parents read) [tip]).2.2
  apply List.all_eq_true.mpr
  intro e mem
  by_cases hit : e.next ∈ walk v.log tip
  · simp [hit]
    exact fun x hx => h e mem hit hx
  · simp [hit]

private theorem one_candidate {xs : List String} {id} (distinct : xs.Nodup)
    (unique : ∀ k, k ∈ xs ↔ k = id) : xs = [id] := by
  cases xs with
  | nil => have h := (unique id).mpr rfl; contradiction
  | cons a xs =>
    have eq := (unique a).mp (.head _)
    subst a
    cases xs with
    | nil => rfl
    | cons b ys =>
      have eq := (unique b).mp (.tail _ (.head _))
      subst b
      exact False.elim ((List.nodup_cons.mp distinct).1 (.head _))

theorem base_exact {f v} (read : Probe.inspect f openView = .ok v) (a b id : String) :
    base v.log a b = .ok id ↔ seen v.log a = true ∧ seen v.log b = true ∧
      ∀ k, Maximal v.log a b k ↔ k = id := by
  constructor
  · intro ok
    have result := sole_base ok
    unfold base at ok
    split at ok
    · next valid =>
      simp only [Bool.and_eq_true] at valid
      exact ⟨valid.1.1.1,valid.1.1.2,result⟩
    · contradiction
  · rintro ⟨ha,hb,only⟩
    have left := opened_walk read a
    have right := opened_walk read b
    have distinct : (frontier v.log a b).Nodup := (set_keys _).filter _
    have singleton := one_candidate distinct fun k =>
      (maximal_exact left right k).trans (only k)
    simp [base,ha,hb,left,right,singleton]

-- Missing endpoints, no common ancestor and multiple maximal common
-- ancestors have the same externally visible conflict decision.
theorem base_refused {f v} (read : Probe.inspect f openView = .ok v) (a b : String) :
    base v.log a b = .error "conflict" ↔
      ¬ (seen v.log a = true ∧ seen v.log b = true ∧ ∃ id, ∀ k, Maximal v.log a b k ↔ k = id) := by
  constructor
  · rintro bad ⟨ha,hb,id,only⟩
    rw [(base_exact read a b id).mpr ⟨ha,hb,only⟩] at bad
    contradiction
  · intro refused
    cases h : base v.log a b with
    | ok id =>
      obtain ⟨ha,hb,only⟩ := (base_exact read a b id).mp h
      exact False.elim (refused ⟨ha,hb,id,only⟩)
    | error e =>
      unfold base at h
      split at h
      · split at h <;> cases h; rfl
      · cases h; rfl

end Tig
