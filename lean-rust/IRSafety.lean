import CompilerCheck

namespace Tig.IRSafety

-- Overapproximate control flow. Every branch, join point and return is
-- available at any time in its function. Keep all created closures alive.
inductive Failure where
  | panic | missing | external | unreachable | tainted
  deriving Inhabited

inductive Site where
  | call (target : Nat)
  | capture (target : Nat)
  | invoke
  | foreign (index : Nat) (name symbol : String)
  | trap (reason : Failure)
  deriving Inhabited

abbrev Table := List (List Site)
abbrev Bindings := List (String × String)

def permits (imports : Bindings) (size : Nat) : Site → Bool
  | .call i | .capture i => i < size
  | .invoke => true
  | .foreign i name symbol => imports[i]? == some (name,symbol)
  | .trap _ => false

def check (imports : Bindings) (size : Nat) (table : Table) :=
  0 < size && table.length == size && table.all fun row => row.all (permits imports size)

def Contains (table : Table) (pc : Nat) (site : Site) :=
  ∃ row, table[pc]? = some row ∧ site ∈ row

-- Start with no callbacks or return addresses. An indirect application
-- or a primitive such as Thunk.get can invoke any saved closure.
inductive At (table : Table) : Nat → List Nat → List Nat → Prop where
  | entry : At table 0 [] []
  | call {pc frames saved n} : At table pc frames saved → Contains table pc (.call n) →
      At table n (pc::frames) saved
  | capture {pc frames saved n} : At table pc frames saved → Contains table pc (.capture n) →
      At table pc frames (n::saved)
  | indirect {pc frames saved n} : At table pc frames saved → Contains table pc .invoke →
      n ∈ saved → At table n (pc::frames) saved
  | callback {pc frames saved n i name symbol} : At table pc frames saved →
      Contains table pc (.foreign i name symbol) → n ∈ saved → At table n (pc::frames) saved
  | resume {pc caller frames saved} : At table pc (caller::frames) saved →
      At table caller frames saved

-- Lookup failures have explicit outcomes, even if the missing function
-- has no body from which another transition could be taken.
inductive Fails (imports : Bindings) (table : Table) : Failure → Prop where
  | lookup {pc frames saved} : At table pc frames saved → table[pc]? = none →
      Fails imports table .missing
  | closure {pc frames saved n} : At table pc frames saved → n ∈ saved → table[n]? = none →
      Fails imports table .missing
  | importCall {pc frames saved i name symbol} : At table pc frames saved →
      Contains table pc (.foreign i name symbol) → imports[i]? ≠ some (name,symbol) →
      Fails imports table .external
  | trap {pc frames saved reason} : At table pc frames saved → Contains table pc (.trap reason) →
      Fails imports table reason

variable {imports : Bindings} {table : Table} {size pc : Nat} {frames saved : List Nat}

theorem checked_site (ok : check imports size table = true) {site} (h : Contains table pc site) :
    permits imports size site = true := by
  obtain ⟨row,lookup,mem⟩ := h
  have all := (Bool.and_eq_true_iff.mp ok).2
  exact List.all_eq_true.mp (List.all_eq_true.mp all row (List.mem_of_getElem? lookup)) site mem

theorem in_bounds (ok : check imports size table = true) (h : At table pc frames saved) :
    pc < size ∧ (∀ i ∈ frames, i < size) ∧ (∀ i ∈ saved, i < size) := by
  induction h with
  | entry =>
    have root := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    exact ⟨of_decide_eq_true root,by simp,by simp⟩
  | call _ site ih =>
    exact ⟨of_decide_eq_true (checked_site ok site),List.forall_mem_cons.mpr ⟨ih.1,ih.2.1⟩,ih.2.2⟩
  | capture _ site ih =>
    exact ⟨ih.1,ih.2.1,List.forall_mem_cons.mpr
      ⟨of_decide_eq_true (checked_site ok site),ih.2.2⟩⟩
  | indirect _ _ h ih | callback _ _ h ih =>
    exact ⟨ih.2.2 _ h,List.forall_mem_cons.mpr ⟨ih.1,ih.2.1⟩,ih.2.2⟩
  | resume _ ih =>
    have ⟨first,rest⟩ := List.forall_mem_cons.mp ih.2.1
    exact ⟨first,rest,ih.2.2⟩

theorem safe (ok : check imports size table = true) (reason) : ¬ Fails imports table reason := by
  have length := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have found {n} (lt : n < size) : table[n]? ≠ none := by
    rw [← length] at lt
    rw [List.getElem?_eq_getElem lt]
    simp
  intro fault
  cases fault with
  | lookup h missing => exact found (in_bounds ok h).1 missing
  | closure h mem missing => exact found ((in_bounds ok h).2.2 _ mem) missing
  | importCall _ site wrong => exact wrong (eq_of_beq (checked_site ok site))
  | trap _ site => have bad : false = true := checked_site ok site; contradiction

end Tig.IRSafety
