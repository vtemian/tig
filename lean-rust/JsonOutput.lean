import Objects

namespace Tig

def line (b : Bytes) := b ++ [10]
def idLine (id : String) := line (utf8 id)

def escapeByte (b : UInt8) : Bytes :=
  if b == 34 || b == 92 then [92,b]
  else if b < 32 then [92,117,48,48] ++ utf8 (String.mk (byteHex b))
  else [b]

def quoted (s : String) : Bytes := 34 :: ((utf8 s).flatMap escapeByte ++ [34])

def comma (xs : List Bytes) := (xs.intersperse [44]).flatten

def jsonObject (m : Entries) : Bytes :=
  let items := m.map fun kv => quoted kv.1 ++ 58 :: quoted kv.2
  line (123 :: (comma items ++ [125]))

def jsonArray (ids : List String) : Bytes :=
  line (91 :: (comma (ids.map quoted) ++ [93]))

-- The byte fold corresponds to appending to the existing output buffer.
theorem quote_append (out : Bytes) (s : String) :
    (utf8 s).foldl (fun acc b => acc ++ escapeByte b) (out ++ [34]) ++ [34] =
      out ++ quoted s := by
  have append (bs acc : Bytes) :
      bs.foldl (fun a b => a ++ escapeByte b) acc = acc ++ bs.flatMap escapeByte := by
    induction bs generalizing acc with
    | nil => simp
    | cons b tail ih => simp [ih]
  simp [append, quoted]

theorem plain_json (bs : Bytes)
    (safe : ∀ b ∈ bs, 32 ≤ b ∧ b ≠ 34 ∧ b ≠ 92) : bs.flatMap escapeByte = bs := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
    obtain ⟨lower,a,c⟩ := safe b (by simp)
    rw [List.flatMap_cons, ih (fun x hx => safe x (by simp [hx]))]
    simp [escapeByte,a,c,show ¬ b < 32 from Nat.not_lt.mpr lower]

#guard jsonObject [("a\nλ","id")] == utf8 "{\"a\\u000aλ\":\"id\"}\n"
#guard jsonArray ["x","\\","\""] == utf8 "[\"x\",\"\\\\\",\"\\\"\"]\n"
#guard jsonObject [] == utf8 "{}\n" && jsonArray [] == utf8 "[]\n"

end Tig
