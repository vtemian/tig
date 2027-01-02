import Retry

namespace Tig

private theorem next_result {α β} {files p} {k : α → Probe β} {a result}
    (h : Probe.inspect files (p : Probe α) = .ok a)
    (tail : Probe.inspect files (k a) = result) :
    Probe.inspect files (p >>= k) = result := by
  rw [Probe.inspect_bind,h]
  exact tail

-- Compare both dry plans on precisely the same file map. They share every
-- read through formation of the candidate ID. Only the guard differs.
theorem wrong_edit {f v name expected incoming batch changes p required}
    (ok : Probe.inspect f (View.edit v name expected incoming none batch changes) = .ok p)
    (wrong : required ≠ p.row.next) :
    Probe.inspect f (v.edit name expected incoming (some required) batch changes) = .error "conflict" := by
  unfold View.edit at ok ⊢
  obtain ⟨_,root,h⟩ := Probe.sequence ok
  apply next_result root
  obtain ⟨_,pre,h⟩ := Probe.sequence h
  apply next_result pre
  obtain ⟨_,dirty,h⟩ := Probe.sequence h
  apply next_result dirty
  obtain ⟨⟨_,_⟩,fold,h⟩ := Probe.sequence h
  apply next_result fold
  obtain ⟨_,checked,h⟩ := Probe.sequence h
  apply next_result checked
  obtain ⟨⟨key,_⟩,stored,h⟩ := Probe.sequence h
  apply next_result stored
  simp only [Option.any, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_,row,_⟩ := prepare_link h
  rw [row] at wrong
  change required ≠ key at wrong
  simp only [Option.any,bne_iff_ne.mpr wrong,↓reduceIte]
  rfl

theorem wrong_merge {f v name expected incoming p required}
    (ok : Probe.inspect f (View.mergeInto v name expected incoming none) = .ok p)
    (valid : hexWord 64 required = true) (wrong : required ≠ p.row.next) :
    Probe.inspect f (v.mergeInto name expected incoming (some required)) = .error "conflict" := by
  unfold View.mergeInto at ok ⊢
  obtain ⟨_,cas,h⟩ := Probe.sequence ok
  apply next_result cas
  simp only [Option.any,valid,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h ⊢
  obtain ⟨_,guard,h⟩ := Probe.sequence h
  apply next_result guard
  obtain ⟨_,base,h⟩ := Probe.sequence h
  apply next_result base
  obtain ⟨_,b,h⟩ := Probe.sequence h
  apply next_result b
  obtain ⟨_,x,h⟩ := Probe.sequence h
  apply next_result x
  obtain ⟨_,y,h⟩ := Probe.sequence h
  apply next_result y
  obtain ⟨_,edits,edit⟩ := Probe.sequence h
  exact next_result edits (wrong_edit edit wrong)

theorem wrong_guard {f name expected incoming p required}
    (ok : Probe.inspect f (mergePlan name expected incoming none) = .ok (.publish p))
    (valid : hexWord 64 required = true) (wrong : required ≠ p.row.next) :
    Probe.inspect f (guardedPlan name expected incoming required) = .error "conflict" := by
  obtain ⟨_,opened,h⟩ := Probe.sequence ok
  obtain ⟨_,merge,answer⟩ := Probe.sequence h
  cases answer
  apply next_result opened
  rw [Probe.inspect_bind,wrong_merge merge valid wrong]
  rfl

-- The CAS check has priority over guard syntax. With a matching CAS,
-- malformed requirements fail before ancestry or the first manifest.
theorem guard_syntax {v : View} {name expected incoming required}
    (cas : v.expect name expected = .done ())
    (bad : hexWord 64 required = false) :
    v.mergeInto name expected incoming (some required) = .fail "invalid required ID" := by
  rw [View.mergeInto,cas]
  simp only [Option.any,bad,Bool.not_false,↓reduceIte]
  rfl

end Tig
