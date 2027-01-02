import Paths

namespace Tig.Continuity.Wire
open Numbered

def tip (ref : String) : List Row → Option String
  | [] => none
  | r :: rs => if r.name == ref then some r.next else tip ref rs

theorem head_exact (name : String) (v : View) :
    tip name (v.rows.map Prod.fst).reverse = head name v.log := by
  rw [← List.map_reverse,View.log,events]
  induction v.rows.reverse with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,tip,List.map_cons,head,ih]
    rfl

-- No dictionary crosses the restart boundary. Each audited image has
-- its own finite assignment, including the seal of the final row.
def Audited (rs : List Row) :=
  ∃ (v : View) (a : Dictionary) (seed : a.Seeded),
    v.rows.map Prod.fst = rs ∧ a.Covers v.rows.reverse ∧
    let es := entries (a.index seed) v.rows.reverse
    audit es = true ∧ Disk.Digests a.sealOf es ∧
      a.lookup (utf8 (lastSeal "" rs)) = some (cursor es).2

theorem audited {f v} (read : Probe.inspect f openView = .ok v) :
    Audited (v.rows.map Prod.fst) := by
  obtain ⟨seed,_,cover,ok,_⟩ := Dictionary.opened read Dictionary.initial Dictionary.initial_seeded
  have stamp := (Permit.frame seed cover).2
  rw [List.reverse_reverse] at stamp
  exact ⟨v,_,seed,rfl,cover,ok,Dictionary.rows_sealed seed cover,stamp⟩

def Update (p : Proposal) :=
  address (snapshot p.target) = p.row.next ∧
  readSnapshot (snapshot p.target) = .ok p.target ∧
  readLog p.bytes = .ok (p.prior.rows.map Prod.fst ++ [p.row]) ∧
  Audited (p.prior.rows.map Prod.fst ++ [p.row])

theorem update {p f} (ok : Admitted f p) : Update p := by
  have openNext := Permit.reopen ok
  have parsed : readLog p.bytes = .ok (p.nextView.rows.map Prod.fst) := by
    obtain ⟨raw,file,decoded,_⟩ := open_iff.mp openNext
    have same : p.bytes = raw := by simpa [Permit.live,Image.files,p.projection] using file
    rw [same]
    exact decoded
  have checked := audited openNext
  simp only [Proposal.nextView,List.map_append,List.map_singleton] at parsed checked
  exact ⟨ok.1.target.2.1,ok.1.target.2.2,parsed,checked⟩

-- A change of directory contents that leaves the journal untouched
-- requires no update. A visible rename need not have returned a receipt.
inductive Trace (start : Bytes) : Bytes → Prop where
  | stop : Trace start start
  | publish {old p} : Trace start old → readLog old = .ok (p.prior.rows.map Prod.fst) →
      Update p → Trace start p.bytes

def Kept (past : List Row) (name receipt : String) (final : Bytes) :=
  ∃ more, let rs := past ++ more
    readLog final = .ok rs ∧ Audited rs ∧
      ∃ last, tip name rs.reverse = some last ∧ last ≠ "" ∧ Descendant receipt last

theorem next_tip {p name receipt last} (step : Update p)
    (before : tip name (p.prior.rows.map Prod.fst).reverse = some last)
    (nonempty : last ≠ "") (old : Descendant receipt last) :
    ∃ next, tip name (p.prior.rows.map Prod.fst ++ [p.row]).reverse = some next ∧
      next ≠ "" ∧ Descendant receipt next := by
  rw [List.reverse_append]
  change ∃ next, tip name (p.row :: (p.prior.rows.map Prod.fst).reverse) = some next ∧
    next ≠ "" ∧ Descendant receipt next
  rw [tip]
  split
  · next same =>
    have prior : head p.event.name p.prior.log = some last := by
      rw [head_exact,← eq_of_beq same] at before
      exact before
    have first := parent p.allowed prior
    change (if p.target.first.isEmpty then none else some p.target.first) = some last at first
    split at first
    · contradiction
    rw [← step.1]
    refine ⟨_,rfl,?_,.child old step.2.1 (Option.some.inj first)⟩
    intro empty
    have size := address_length (snapshot p.target)
    rw [empty] at size
    contradiction
  · exact ⟨last,before,nonempty,old⟩

theorem keep {start final past name receipt} (initial : Kept past name receipt start)
    (run : Trace start final) : Kept past name receipt final := by
  induction run with
  | stop => exact initial
  | @publish old p _ read step ih =>
    obtain ⟨more,parsed,_,last,tipOK,present,chain⟩ := ih
    have same := Except.ok.inj (read.symm.trans parsed)
    rw [← same] at tipOK
    obtain ⟨next,headOK,nonempty,desc⟩ := next_tip step tipOK present chain
    refine ⟨more ++ [p.row],?_⟩
    dsimp only
    rw [← List.append_assoc,← same]
    exact ⟨step.2.2.1,step.2.2.2,next,headOK,nonempty,desc⟩

theorem survived {p final} (step : Update p) (future : Trace p.bytes final) :
    Kept (p.prior.rows.map Prod.fst ++ [p.row]) p.row.name p.row.next final := by
  apply keep _ future
  refine ⟨[],?_⟩
  dsimp only
  rw [List.append_nil]
  refine ⟨step.2.2.1,step.2.2.2,p.row.next,by simp [tip],?_,.origin⟩
  rw [← step.1]
  intro empty
  have size := address_length (snapshot p.target)
  rw [empty] at size
  contradiction

theorem reloaded {past name receipt final rs} (h : Kept past name receipt final)
    (loaded : readLog final = .ok rs) :
    ∃ more, rs = past ++ more ∧ Audited rs ∧
      ∃ last, tip name rs.reverse = some last ∧ last ≠ "" ∧ Descendant receipt last := by
  obtain ⟨more,parsed,audit,tipOK⟩ := h
  have eq := Except.ok.inj (loaded.symm.trans parsed)
  exact ⟨more,eq,eq.symm ▸ audit,eq.symm ▸ tipOK⟩

end Tig.Continuity.Wire
