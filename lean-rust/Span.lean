import Platform

namespace Tig.Packed

def suffix (a : ByteArray) (i : Nat) := (unpack a).drop i

@[simp] theorem length (a : ByteArray) : (unpack a).length = a.size := by
  cases a; simp [unpack,ByteArray.size]

theorem next {a : ByteArray} {i} (h : i < a.size) :
    suffix a i = a[i] :: suffix a (i+1) := by
  have within : i < (unpack a).length := by simpa using h
  rw [suffix,List.drop_eq_getElem_cons within]
  cases a
  rfl

private theorem plus (i j : USize) (h : i.toNat+j.toNat < USize.size) :
    (i+j).toNat = i.toNat+j.toNat := by
  rw [USize.toNat_add]
  exact Nat.mod_eq_of_lt h

-- The offset addition and cursor increment are both in range. The
-- termination metric and all bounds are erased in the executable.
private def compareAt (a b : ByteArray) (i j stop : USize)
    (endAt : stop.toNat = b.size) (left : i.toNat+b.size ≤ a.size)
    (fits : i.toNat+b.size ≤ USize.size) : Bool :=
  if h : j < stop then
    have more := USize.lt_iff_toNat_lt.mp h
    a.uget (i+j) (by rw [plus i j (by omega)]; omega) ==
      b.uget j (by omega) && compareAt a b i (j+1) stop endAt left fits
  else true
termination_by b.size - j.toNat
decreasing_by
  have n : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt_32 (by decide)
  have small : stop.toNat < USize.size := stop.toFin.isLt
  rw [plus j 1 (by omega)]
  omega

private theorem compare_exact (a b : ByteArray) (i j stop : USize)
    (endAt : stop.toNat = b.size) (left : i.toNat+b.size ≤ a.size)
    (fits : i.toNat+b.size ≤ USize.size)
    (hit : compareAt a b i j stop endAt left fits = true) :
    (suffix a (i.toNat+j.toNat)).take (b.size-j.toNat) = suffix b j.toNat := by
  rw [compareAt] at hit
  split at hit
  · next h =>
    have more := USize.lt_iff_toNat_lt.mp h
    have n : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt_32 (by decide)
    have small : stop.toNat < USize.size := stop.toFin.isLt
    have step : (j+1).toNat = j.toNat+1 := by rw [plus j 1 (by omega),n]
    obtain ⟨byte,rest⟩ := Bool.and_eq_true_iff.mp hit
    have ih := compare_exact a b i (j+1) stop endAt left fits rest
    rw [step,← Nat.add_assoc] at ih
    have same : a.get (i+j).toNat (by rw [plus i j (by omega)]; omega) =
        b.get j.toNat (by omega) := beq_iff_eq.mp byte
    simp only [plus i j (by omega)] at same
    rw [next (show i.toNat+j.toNat < a.size by omega), next (show j.toNat < b.size by omega)]
    have size : b.size - j.toNat = (b.size - (j.toNat+1)) + 1 := by omega
    rw [size,List.take_succ_cons,ih]
    exact congrArg (fun x => x :: suffix b (j.toNat+1)) same
  · next h =>
    have past : b.size ≤ j.toNat := by rw [USize.lt_iff_toNat_lt] at h; omega
    rw [Nat.sub_eq_zero_of_le past,List.take_zero]
    exact (List.drop_eq_nil_of_le (by simpa using past : (unpack b).length ≤ j.toNat)).symm
termination_by b.size - j.toNat
decreasing_by rw [step]; omega

def matchesAt (a : ByteArray) (i : Nat) (expected : ByteArray) : Bool :=
  if h : i + expected.size ≤ a.size ∧ i + expected.size < USize.size then
    have e := USize.toNat_ofNat_of_lt' (n := i) (by omega)
    compareAt a expected (USize.ofNat i) 0 (USize.ofNat expected.size)
      (USize.toNat_ofNat_of_lt' (by omega)) (by rw [e]; omega) (by rw [e]; omega)
  else false

theorem matched {a i expected} (hit : matchesAt a i expected = true) :
    suffix a i = unpack expected ++ suffix a (i + expected.size) := by
  unfold matchesAt at hit
  split at hit
  · next h =>
    have equal := compare_exact _ _ _ _ _ _ _ _ hit
    simp only [USize.toNat_zero,Nat.add_zero,Nat.sub_zero,
      USize.toNat_ofNat_of_lt' (n := i) (by omega)] at equal
    have eq := List.take_append_drop expected.size (suffix a i)
    rw [equal,suffix,suffix,List.drop_zero,List.drop_drop] at eq
    exact eq.symm
  · contradiction

#guard matchesAt (pack [1,2,3]) 1 (pack [2,3])
#guard !matchesAt (pack [1,2,3]) 2 (pack [3,0])
#guard !matchesAt (pack [1,2,3]) 1 (pack [2,4])
#guard matchesAt (pack [1,2,3]) 3 (pack [])

end Tig.Packed
