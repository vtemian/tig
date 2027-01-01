module
import Std
import all Init.Data.String.Extra

namespace Tig.Encoding

section
variable (consumed : ∀ (pre xs : List UInt8) (c : Char),
  String.utf8DecodeChar? ⟨(pre ++ xs).toArray⟩ pre.length = some c →
  ∃ tail, xs = String.utf8EncodeChar c ++ tail)
include consumed

private theorem validated (pre xs : List UInt8) (acc : String)
    (ok : String.validateUTF8.loop ⟨(pre ++ xs).toArray⟩ pre.length = some ()) :
    (String.fromUTF8.loop ⟨(pre ++ xs).toArray⟩ pre.length acc).data.flatMap
      String.utf8EncodeChar = acc.data.flatMap String.utf8EncodeChar ++ xs := by
  let a := ByteArray.mk (pre ++ xs).toArray
  rw [String.validateUTF8.loop] at ok
  rw [String.fromUTF8.loop]
  by_cases more : pre.length < a.size
  · rw [if_pos more] at ok ⊢
    cases hit : String.utf8DecodeChar? a pre.length with
    | none => rw [hit] at ok; contradiction
    | some c =>
      rw [hit] at ok
      obtain ⟨tail,eq⟩ := consumed pre xs c hit
      have valid : String.validateUTF8.loop ⟨((pre ++ String.utf8EncodeChar c) ++ tail).toArray⟩
          (pre ++ String.utf8EncodeChar c).length = some () := by
        rw [List.append_assoc,← eq,List.length_append,String.length_utf8EncodeChar]
        exact ok
      have step := validated (pre ++ String.utf8EncodeChar c) tail (acc.push c) valid
      simp only [List.append_assoc,List.length_append,String.length_utf8EncodeChar,
        String.data_push,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        ← eq] at step
      exact step
  · have eq : xs = [] := by simpa [a,ByteArray.size] using more
    rw [if_neg more,eq,List.append_nil]
termination_by xs.length
decreasing_by
  rw [eq,List.length_append,String.length_utf8EncodeChar]
  have := c.utf8Size_pos
  omega

public theorem spelling (xs : List UInt8) (s : String)
    (ok : String.fromUTF8? ⟨xs.toArray⟩ = some s) : s.toUTF8.data.toList = xs := by
  unfold String.fromUTF8? at ok
  split at ok
  · next valid =>
    cases ok
    have read : String.validateUTF8.loop ⟨xs.toArray⟩ 0 = some () := by
      unfold String.validateUTF8 at valid
      cases eq : String.validateUTF8.loop ⟨xs.toArray⟩ 0 <;> simp_all
    exact validated consumed [] xs "" read
  · contradiction

end
end Tig.Encoding
