import Objects
import Span

namespace Tig.Packed

-- A hint is local to one open. It carries canonical bytes, not a
-- certificate about any file that has yet to be read.
structure Cell where
  key : String
  value : String
  wire : ByteArray
  canonical : unpack wire = frame key ++ frame value
  fields : Fits key ∧ Fits value
  shape : hexWord 2 key = true ∧ hexWord 64 value = true

private instance decFits (s : String) : Decidable (Fits s) := by
  unfold Fits
  infer_instance

def cell (p : String × String) : Option Cell :=
  if h : hexWord 2 p.1 = true ∧ hexWord 64 p.2 = true then
    if f : Fits p.1 ∧ Fits p.2 then
      some ⟨p.1,p.2,pack (frame p.1 ++ frame p.2),unpack_pack _,f,h⟩
    else none
  else none

structure Template where
  parent : String
  header : ByteArray
  cells : List Cell
  canonical : unpack header = snapshot ⟨parent,"",[]⟩
  fields : Fits parent ∧ Fits ""
  shape : parentsOK parent "" = true

def template (id : String) (tree : Entries) : Option Template :=
  if h : parentsOK id "" = true then
    if f : Fits id ∧ Fits "" then
      (tree.mapM cell).map fun entries =>
        ⟨id,pack (snapshot ⟨id,"",[]⟩),entries,unpack_pack _,f,h⟩
    else none
  else none

-- Only a changed slot needs decoding. This guess has no authority.
-- It is accepted only after matching its canonical frame at the cursor.
private def guess (a : ByteArray) (i width : Nat) : Option Cell := do
  let (k,tail) ← (text (unpack (a.extract i (i+width)))).toOption
  let (v,_) ← (text tail).toOption
  cell (k,v)

private def selectCell (a : ByteArray) (i : Nat) (old : Cell) :
    Option { c : Cell // suffix a i = unpack c.wire ++ suffix a (i+c.wire.size) } :=
  if hit : matchesAt a i old.wire then some ⟨old,matched hit⟩
  else
    match guess a i old.wire.size with
    | none => none
    | some c =>
      if hit : matchesAt a i c.wire then some ⟨c,matched hit⟩ else none

private theorem cell_checked (c : Cell) {prev} (ordered : prev < c.key) :
    entryCheck true prev c.key c.value = .ok () := by
  simp [entryCheck,ordered,c.shape.1,c.shape.2]

private def scan (a : ByteArray) (i : Nat) (prev : String) (cells : List Cell) :
    Option { es : Entries // suffix a i = pairs es ∧ Ordered true prev es } :=
  match cells with
  | [] =>
    if h : i = a.size then
      some ⟨[],by simp [suffix,h,pairs,List.drop_eq_nil_of_le],trivial⟩
    else none
  | old :: rest =>
    match selectCell a i old with
    | none => none
    | some ⟨c,wire⟩ =>
      if ordered : prev < c.key then
        match scan a (i+c.wire.size) c.key rest with
        | none => none
        | some ⟨es,eq,valid⟩ =>
          some ⟨(c.key,c.value)::es,by rw [wire,c.canonical,eq,pairs],
            c.fields.1,c.fields.2,cell_checked c ordered,valid⟩
      else none

private def tryChild (a : ByteArray) (t : Template) :
    Option { s : Snapshot // readSnapshot (unpack a) = .ok s } :=
  if header : matchesAt a 0 t.header then
    match scan a t.header.size "" t.cells with
    | none => none
    | some ⟨tree,eq,valid⟩ =>
      some ⟨⟨t.parent,"",tree⟩,by
        have wire := matched header
        rw [Nat.zero_add,eq,t.canonical] at wire
        have exactBytes : unpack a = snapshot ⟨t.parent,"",tree⟩ := by
          simpa [suffix,snapshot,tagged,pairs] using wire
        rw [exactBytes]
        exact snapshot_exact _ t.fields.1 t.fields.2 t.shape valid⟩
  else none

def decode (a : ByteArray) (hint : Option Template) : Result Snapshot :=
  match hint.bind (tryChild a) with
  | some s => .ok s.val
  | none => readSnapshot (unpack a)

-- Includes malformed frames, trailing bytes, other parents and shapes.
theorem decode_exact (a : ByteArray) (hint : Option Template) :
    decode a hint = readSnapshot (unpack a) := by
  unfold decode
  split
  · next s _ => exact s.property.symm
  · rfl

private def checkChild : Bool :=
  let id := address []
  let alt := address [1]
  let base := [("00",id),("31",alt),("ff",id)]
  let child : Snapshot := ⟨id,"",[("00",id),("31",id),("ff",id)]⟩
  let wire := snapshot child
  match template id base with
  | none => false
  | some t =>
    ((tryChild (pack wire) t).map Subtype.val == some child) &&
    (tryChild (pack (wire ++ [0])) t).isNone &&
    (tryChild (pack (wire.dropLast)) t).isNone &&
    (tryChild (pack (snapshot ⟨id,"",base.reverse⟩)) t).isNone

#guard checkChild

end Tig.Packed
