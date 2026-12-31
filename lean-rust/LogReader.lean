import Segments
import Journal

namespace Tig.Packed

-- A successful scan accounts for the complete encoded suffix at this
-- cursor, including the final empty field and matching seal.
private def scanLog (a : ByteArray) (i : Nat) (prior : String) :
    Nat → Option { rs : List Row // suffix a i = encodeRows prior rs ∧ Fits "" ∧ Encodable prior rs }
  | 0 => none
  | fuel+1 => do
    let name ← segment a i
    let expected ← segment a name.next
    if empty : name.value.isEmpty = true then
      if footer : name.value = "" ∧ prior.isEmpty = false ∧ expected.value = prior ∧
          expected.next = a.size then
        some ⟨[],by
          rw [name.wire,expected.wire,footer.1,footer.2.2.1,footer.2.2.2]
          simp [suffix,List.drop_eq_nil_of_le,encodeRows],
          footer.1 ▸ name.fits,footer.2.1,footer.2.2.1 ▸ expected.fits⟩
      else none
    else
      let target ← segment a expected.next
      let stamp ← segment a target.next
      let r : Row := ⟨name.value,expected.value,target.value⟩
      match good : verifyRow prior r stamp.value with
      | .error _ => none
      | .ok () =>
        let ⟨rs,wire,blank,checked⟩ ← scanLog a stamp.next stamp.value fuel
        have eq := (seal_bound good).2.2
        some ⟨r::rs,by
          rw [name.wire,expected.wire,target.wire,stamp.wire,wire,eq,encodeRows]
          simp [r,Row.command],
          blank,Bool.eq_false_iff.mpr empty,name.fits,expected.fits,target.fits,eq ▸ stamp.fits,
          eq ▸ good,eq ▸ checked⟩

private def tryLog (a : ByteArray) :
    Option { rs : List Row // readLog (unpack a) = .ok rs } := do
  let header := pack magic
  if h : matchesAt a 0 header then
    let ⟨rs,wire,blank,checked⟩ ← scanLog a header.size "" (a.size+1)
    some ⟨rs,by
      have bytes := matched h
      rw [Nat.zero_add,wire] at bytes
      have eq : unpack a = encodeLog rs := by simpa [suffix,header,encodeLog] using bytes
      rw [eq]
      exact log_exact blank checked⟩
  else none

def logAt (a : ByteArray) : Result (List Row) :=
  match tryLog a with
  | some rs => .ok rs.val
  | none => readLog (unpack a)

theorem logAt_exact (a : ByteArray) : logAt a = readLog (unpack a) := by
  unfold logAt
  split
  · next rs _ => exact rs.property.symm
  · rfl

#guard show Bool from Id.run do
  let rows : List Row := [⟨"main","",address (snapshot {})⟩,⟨"b","",address [1]⟩]
  let raw := encodeLog rows
  return ((tryLog (pack raw)).map Subtype.val == some rows) &&
    (tryLog (pack raw.dropLast)).isNone &&
    (tryLog (pack (raw ++ [0]))).isNone &&
    (tryLog (pack (encodeLog []))).isNone

end Tig.Packed
