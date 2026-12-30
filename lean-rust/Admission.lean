import Restart

namespace Tig

-- Covers refs (up to 128 characters), IDs, seals, and the empty footer
-- delimiter. No round-trip hypothesis about arbitrary-sized file contents.
def ShortStrings : Prop := ∀ s : String, s.length ≤ 128 → Fits s

private theorem next_result {α β} {x : Result α} {k : α → Result β} {z}
    (ok : (x >>= k) = .ok z) : ∃ a, x = .ok a ∧ k a = .ok z := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private theorem valid_rows {prior data fuel rows}
    (ok : readRows prior data fuel = .ok rows) : ∀ r ∈ rows, r.valid = true := by
  induction fuel generalizing prior data rows with
  | zero => contradiction
  | succ n ih =>
    rw [readRows] at ok
    obtain ⟨⟨name,a⟩,_,ok⟩ := next_result ok
    dsimp only at ok
    split at ok
    · obtain ⟨⟨_,_⟩,_,ok⟩ := next_result ok
      dsimp only at ok
      split at ok
      · contradiction
      simp only [pure_bind] at ok
      split at ok
      · contradiction
      cases ok; simp
    · simp only [pure_bind] at ok
      obtain ⟨⟨_,_⟩,_,ok⟩ := next_result ok
      obtain ⟨⟨_,_⟩,_,ok⟩ := next_result ok
      obtain ⟨⟨_,_⟩,_,ok⟩ := next_result ok
      obtain ⟨⟨⟩,verified,ok⟩ := next_result ok
      obtain ⟨tail,read,done⟩ := next_result ok
      cases done
      exact List.forall_mem_cons.mpr ⟨(seal_bound verified).1,ih read⟩

theorem decoded_rows {data rows} (ok : readLog data = .ok rows) : ∀ r ∈ rows, r.valid = true := by
  unfold readLog at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  exact valid_rows ok

private theorem hex_length {s} (ok : hexWord 64 s = true) : s.length = 64 :=
  eq_of_beq (Bool.and_eq_true_iff.mp ok).1

private theorem hex_present {s} (ok : hexWord 64 s = true) : s.isEmpty = false := by
  have length := hex_length ok
  apply Bool.eq_false_iff.mpr
  intro h
  rw [empty_expected h] at length
  contradiction

theorem encode_valid {rows : List Row} (fits : ShortStrings) (valid : ∀ r ∈ rows, r.valid = true)
    (prior) (footer : rows = [] → hexWord 64 prior = true) : Encodable prior rows := by
  have short {s} (id : hexWord 64 s = true) := fits s (by rw [hex_length id]; decide)
  induction rows generalizing prior with
  | nil => exact ⟨hex_present (footer rfl),short (footer rfl)⟩
  | cons r tail ih =>
    have head := valid r (by simp)
    have stamp : hexWord 64 (r.seal prior) = true := address_valid _
    have fields := head
    simp only [Row.valid,validRef,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
               Bool.or_eq_true] at fields
    obtain ⟨⟨⟨⟨name,limit⟩,_⟩,next⟩,expected⟩ := fields
    refine ⟨name,fits _ limit,?_,short next,short stamp,?_,ih
      (fun p h => valid p (List.mem_cons_of_mem _ h)) _ (fun _ => stamp)⟩
    · rcases expected with empty | id
      · rw [empty_expected empty]; exact fits _ (by decide)
      · exact short id
    · simp [verifyRow,head,stamp]

private theorem head_in_log {name id j} (h : head name j = some id) : seen j id = true := by
  induction j with
  | nil => contradiction
  | cons e past ih =>
    unfold head at h
    split at h
    · simp [seen,Option.some.inj h]
    · simp [seen,show past.any (·.next == id) = true from ih h]

theorem Ready.row_valid {f v p} (good : Ready f v p) (old : ClosedLog f v.log) :
    p.row.valid = true := by
  have valid : hexWord 64 p.row.next = true := good.target.2.1 ▸ address_valid _
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨good.name,valid⟩,?_⟩
  by_cases empty : p.row.expected.isEmpty = true
  · simp [empty]
  have cas := eq_of_beq ((authorized ..).mp p.allowed).1
  simp only [Row.attach,empty,good.prior] at cas
  obtain ⟨s,a,_⟩ := old.published (head_in_log cas)
  exact Bool.or_eq_true_iff.mpr (.inr (a.2.1 ▸ address_valid _))

theorem Ready.admitted {f v p} (good : Ready f v p) (fits : ShortStrings)
    (source : v = .blank ∨ Probe.inspect f openView = .ok v)
    (closed : ClosedLog f v.log) : Admitted f p := by
  have base : Grounded f v.rows ∧ ∀ r ∈ v.rows.map Prod.fst, r.valid = true := by
    rcases source with rfl | openOK
    · simp [Grounded,View.blank]
    · obtain ⟨_,_,decode,ground⟩ := open_iff.mp openOK
      exact ⟨ground,decoded_rows decode⟩
  refine ⟨by rw [good.prior]; exact good,by rw [good.prior]; exact base.1,
    fits "" (by decide),?_⟩
  simp only [Proposal.nextView,good.prior,List.map_append,List.map_cons,List.map_nil]
  apply encode_valid fits
  · intro r mem
    rcases List.mem_append.mp mem with prior | last
    · exact base.2 r prior
    · obtain rfl := List.mem_singleton.mp last
      exact good.row_valid closed
  · simp

end Tig
