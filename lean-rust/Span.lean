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

-- Both range checks occur once. No slice or byte list is constructed.
private def compareAt (a b : ByteArray) (i j : Nat) (n : Nat)
    (left : i+n ≤ a.size) (right : j+n ≤ b.size) : Bool :=
  match n with
  | 0 => true
  | k+1 =>
    have x : i < a.size := by omega
    have y : j < b.size := by omega
    a[i] == b[j] && compareAt a b (i+1) (j+1) k (by omega) (by omega)

private theorem compare_exact (a b : ByteArray) (i j n : Nat)
    (left : i+n ≤ a.size) (right : j+n ≤ b.size)
    (hit : compareAt a b i j n left right = true) :
    (suffix a i).take n = (suffix b j).take n := by
  induction n generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [compareAt,Bool.and_eq_true] at hit
    rw [next (show i < a.size by omega), next (show j < b.size by omega),
        List.take_succ_cons,List.take_succ_cons,beq_iff_eq.mp hit.1,ih _ _ _ _ hit.2]

def matchesAt (a : ByteArray) (i : Nat) (expected : ByteArray) : Bool :=
  if h : i + expected.size ≤ a.size then
    compareAt a expected i 0 expected.size h (by simp)
  else false

theorem matched {a i expected} (hit : matchesAt a i expected = true) :
    suffix a i = unpack expected ++ suffix a (i + expected.size) := by
  unfold matchesAt at hit
  split at hit
  · have equal := compare_exact _ _ _ _ _ _ _ hit
    have size : (suffix expected 0).length = expected.size := by simp [suffix]
    rw [List.take_of_length_le (Nat.le_of_eq size)] at equal
    have eq := List.take_append_drop expected.size (suffix a i)
    rw [equal,suffix,suffix,List.drop_zero,List.drop_drop] at eq
    exact eq.symm
  · contradiction

#guard matchesAt (pack [1,2,3]) 1 (pack [2,3])
#guard !matchesAt (pack [1,2,3]) 2 (pack [3,0])
#guard !matchesAt (pack [1,2,3]) 1 (pack [2,4])
#guard matchesAt (pack [1,2,3]) 3 (pack [])

end Tig.Packed
