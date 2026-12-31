module
import Std
import all Init.Data.String.Extra

-- Import the implementation of the pinned library for the two private
-- loops. The public theorem mentions only the ordinary string API.
namespace Tig.Encoding

private theorem loops
    (decode : ∀ (c : Char) (before after : List UInt8),
      String.utf8DecodeChar? ⟨(before ++ (String.utf8EncodeChar c ++ after)).toArray⟩
        before.length = some c)
    (xs : List Char) (before : List UInt8) (acc : String) :
    let a : ByteArray := ⟨(before ++ xs.flatMap String.utf8EncodeChar).toArray⟩
    String.validateUTF8.loop a before.length = some () ∧
      String.fromUTF8.loop a before.length acc = String.mk (acc.data ++ xs) := by
  induction xs generalizing before acc with
  | nil =>
    simp only [List.flatMap_nil,List.append_nil]
    rw [String.validateUTF8.loop,String.fromUTF8.loop]
    simp [ByteArray.size]
  | cons c xs ih =>
    have step := ih (before ++ String.utf8EncodeChar c) (acc.push c)
    simp only [List.append_assoc,List.length_append,String.length_utf8EncodeChar,String.data_push,
      List.cons_append,List.nil_append] at step
    simp only [List.flatMap_cons]
    rw [String.validateUTF8.loop,String.fromUTF8.loop]
    have more : before.length <
        (ByteArray.mk (before ++ (String.utf8EncodeChar c ++ xs.flatMap String.utf8EncodeChar)).toArray).size := by
      simp only [ByteArray.size,List.size_toArray,List.length_append,String.length_utf8EncodeChar]
      have := c.utf8Size_pos
      omega
    simpa only [more,↓reduceIte,decode,Option.getD_some,Bind.bind,Option.bind] using step

public theorem ofBytes
    (decode : ∀ (c : Char) (before after : List UInt8),
      String.utf8DecodeChar? ⟨(before ++ (String.utf8EncodeChar c ++ after)).toArray⟩
        before.length = some c)
    (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  obtain ⟨valid,back⟩ := loops decode s.data [] ""
  change String.validateUTF8.loop s.toUTF8 0 = some () at valid
  change String.fromUTF8.loop s.toUTF8 0 "" = s at back
  simp [String.fromUTF8?,String.validateUTF8,String.fromUTF8,valid,back]

public theorem overlong : String.fromUTF8? ⟨#[192,128]⟩ = none := by
  simp [String.fromUTF8?,String.validateUTF8]
  rw [String.validateUTF8.loop]
  decide

end Tig.Encoding
