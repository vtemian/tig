import Span

namespace Tig.Transfer

-- One call on the same descriptor. The read primitive returns exactly the
-- initialized prefix. The write primitive reports the number it accepted.
abbrev Calls := List (ByteArray × Reply)

inductive Action (α : Type) where
  | more (next : α)
  | done (result : Reply)

structure Machine (α : Type) where
  request : α → ByteArray
  step : α → Reply → Action α

inductive Runs {α} (m : Machine α) : α → Calls → Reply → Prop where
  | stop {s r result} : m.step s r = .done result → Runs m s [(m.request s,r)] result
  | more {s r next tail result} : m.step s r = .more next → Runs m next tail result →
      Runs m s ((m.request s,r)::tail) result

-- Most files fit in one reply. Reuse it until a second chunk arrives.
private def accumulate (acc chunk : ByteArray) :=
  if acc.size = 0 then chunk else acc ++ chunk

def input : Machine ByteArray where
  request _ := ByteArray.empty
  step acc r :=
    if r.errno = 4 then .more acc
    else if r.errno ≠ 0 then .done ⟨r.errno,0,ByteArray.empty⟩
    else if r.raw.size = 0 then .done ⟨0,0,acc⟩
    else .more (accumulate acc r.raw)

def bytesIn (calls : Calls) : Bytes :=
  calls.flatMap fun (_,r) => if r.errno = 0 then r.bytes else []

private theorem added (a b : ByteArray) : unpack (accumulate a b) = unpack a ++ unpack b := by
  unfold accumulate
  split
  · next empty =>
    have nil := List.eq_nil_of_length_eq_zero ((Packed.length a).trans empty)
    rw [nil,List.nil_append]
  · change unpack (ByteArray.append a b) = _
    cases a; cases b
    simp [unpack,ByteArray.append,ByteArray.copySlice,ByteArray.size]

theorem received {acc calls result} (trace : Runs input acc calls result)
    (ok : result.errno = 0) : result.bytes = unpack acc ++ bytesIn calls := by
  induction trace with
  | @stop a r out step =>
    simp only [input] at step
    split at step
    · contradiction
    split at step
    · cases step; contradiction
    split at step
    · next empty =>
      cases step
      have nil : unpack r.raw = [] := List.eq_nil_of_length_eq_zero ((Packed.length _).trans empty)
      simp [bytesIn,nil,Reply.bytes]
    · contradiction
  | @more a r b tail out step _ ih =>
    simp only [input] at step
    split at step
    · next interrupted =>
      cases step
      simpa [bytesIn,interrupted] using ih ok
    split at step
    · contradiction
    · next good =>
      split at step
      · contradiction
      cases step
      rw [ih ok,added]
      simp [bytesIn,(by simpa using good : r.errno = 0),Reply.bytes]

structure Pending where
  count : Nat
  left : ByteArray

def finish (errno : UInt32) (n : Nat) : Action Pending :=
  .done ⟨errno,(min n (2^32-1)).toUInt32,ByteArray.empty⟩

def output : Machine Pending where
  request s := s.left
  step s r :=
    if r.errno = 4 then .more s
    else if r.errno ≠ 0 then finish r.errno s.count
    else
      let n := r.value.toNat
      if n = 0 ∨ s.left.size < n then finish 5 s.count
      else if n = s.left.size then finish 0 (s.count+n)
      else .more ⟨s.count+n,s.left.extract n s.left.size⟩

def bytesOut (calls : Calls) : Bytes :=
  calls.flatMap fun (buf,r) => if r.errno = 0 then (unpack buf).take r.value.toNat else []

private theorem left_after (a : ByteArray) (n : Nat) :
    unpack (a.extract n a.size) = (unpack a).drop n := by
  cases a
  simp [unpack,ByteArray.extract,ByteArray.copySlice,ByteArray.empty,
    ByteArray.emptyWithCapacity,ByteArray.size]
  exact List.take_of_length_le (by simp)

-- An error may leave a written prefix. No short success, zero write or
-- interrupt can be mistaken for completion of a nonempty buffer.
theorem sent {s calls result} (trace : Runs output s calls result) :
    bytesOut calls <+: unpack s.left ∧
      (result.errno = 0 → bytesOut calls = unpack s.left) := by
  induction trace with
  | @stop a r out step =>
    simp only [output,finish] at step
    split at step
    · contradiction
    split at step
    · next bad =>
      cases step
      simp [bytesOut,bad]
    · next good =>
      have success := (by simpa using good : r.errno = 0)
      split at step
      · cases step
        simp [output,bytesOut,success,List.take_prefix]
      split at step
      · next full =>
        cases step
        simp [output,bytesOut,success,full,List.take_of_length_le (Nat.le_of_eq (Packed.length _))]
      · contradiction
  | @more a r b tail out step _ ih =>
    simp only [output,finish] at step
    split at step
    · next interrupted =>
      cases step
      simpa [bytesOut,interrupted] using ih
    split at step
    · contradiction
    · next good =>
      split at step
      · contradiction
      split at step
      · contradiction
      cases step
      simp only [left_after] at ih
      have eq : bytesOut ((output.request a,r)::tail) =
          (unpack a.left).take r.value.toNat ++ bytesOut tail := by
        simp [output,bytesOut,(by simpa using good : r.errno = 0)]
      rw [eq]
      constructor
      · obtain ⟨more,h⟩ := ih.1
        exact ⟨more,by rw [List.append_assoc,h,List.take_append_drop]⟩
      · intro ok
        rw [ih.2 ok,List.take_append_drop]

#guard (match output.step ⟨0,pack [1,2,3]⟩ ⟨0,1,ByteArray.empty⟩ with
  | .more next => next.count == 1 && unpack next.left == [2,3]
  | _ => false)
#guard (match output.step ⟨0,pack [1]⟩ ⟨0,0,ByteArray.empty⟩ with
  | .done reply => reply.errno == 5
  | _ => false)

end Tig.Transfer
