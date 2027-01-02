import Objects

namespace Tig.Packed

-- Only a checked prefix is consumed. On any miss the calling decoder
-- uses the original parser, including its exact error precedence.
structure Segment (a : ByteArray) (i : Nat) where
  value : String
  next : Nat
  fits : Fits value
  wire : suffix a i = frame value ++ suffix a next

private theorem segment_bytes (a : ByteArray) (i n : Nat) (size : i+n ≤ a.size) :
    suffix a i = unpack (a.extract i (i+n)) ++ suffix a (i+n) ∧
    (unpack (a.extract i (i+n))).length = n := by
  have slice : unpack (a.extract i (i+n)) = (suffix a i).take n := by
    cases a
    simp [suffix,unpack,ByteArray.extract,ByteArray.copySlice,ByteArray.empty,
      ByteArray.emptyWithCapacity]
  rw [slice]
  constructor
  · simpa only [suffix,List.drop_drop] using (List.take_append_drop n (suffix a i)).symm
  · rw [List.length_take,suffix,List.length_drop,length]
    omega

private theorem header (a : ByteArray) (i : Nat) (h : i < a.size)
    (zeros : matchesAt a (i+1) (pack (little 7 0)) = true) :
    suffix a i = little 8 a[i].toNat ++ suffix a (i+8) := by
  have fit : a[i].toNat < 256 := UInt8.toNat_lt _
  have lead : suffix a i = a[i] :: suffix a (i+1) := by
    unfold suffix
    rw [List.drop_eq_getElem_cons (by rw [length]; exact h)]
    cases a
    rfl
  have tail := matched zeros
  have width : (pack (little 7 0)).size = 7 := by
    rw [← length,unpack_pack,little_size]
  rw [width,unpack_pack] at tail
  rw [little,Nat.div_eq_of_lt fit,lead,tail]
  simp

-- Framed strings up to 255 bytes (including all object IDs). Only
-- extract after the entire range is known to be present.
def segment (a : ByteArray) (i : Nat) : Option (Segment a i) :=
  if h : i < a.size then
    if z : matchesAt a (i+1) (pack (little 7 0)) then
      let n := a[i].toNat
      if size : i+8+n ≤ a.size then
        let raw := a.extract (i+8) (i+8+n)
        match dec : String.fromUTF8? raw with
        | none => none
        | some s =>
          if eq : same s.toUTF8 raw then
            have bytes : utf8 s = unpack raw := of_decide_eq_true ((same_exact _ _).symm.trans eq)
            have part := segment_bytes a (i+8) n size
            have len : (utf8 s).length = n := bytes ▸ part.2
            have fit : Fits s := by
              constructor
              · rw [len]
                have : n < 256 := UInt8.toNat_lt _
                omega
              · rw [bytes]
                change String.fromUTF8? (pack (unpack raw)) = some s
                rwa [pack_unpack]
            some ⟨s,i+8+n,fit,by
              rw [header a i h z,part.1,frame,field,len,bytes,List.append_assoc]⟩
          else none
      else none
    else none
  else none

def entriesAt (a : ByteArray) (root : Bool) (prev : String) (i : Nat) :
    Nat → Option { es : Entries // suffix a i = pairs es ∧ Ordered root prev es }
  | 0 => none
  | fuel+1 =>
    if h : i = a.size then
      some ⟨[],by simp [suffix,h,pairs,List.drop_eq_nil_of_le],trivial⟩
    else do
      let k ← segment a i
      let v ← segment a k.next
      match valid : entryCheck root prev k.value v.value with
      | .error _ => none
      | .ok () =>
        let ⟨rest,h,ordered⟩ ← entriesAt a root k.value v.next fuel
        some ⟨(k.value,v.value)::rest,by rw [k.wire,v.wire,h,pairs,List.append_assoc],
          k.fits,v.fits,valid,ordered⟩

private def tryBucket (a : ByteArray) (tag : String) :
    Option { es : Entries // readBucket (unpack a) tag = .ok es } := do
  let header := pack (tagged "bucket" [])
  if h : matchesAt a 0 header then
    let ⟨items,wire,order⟩ ← entriesAt a false "" header.size (a.size+1)
    if ne : items.isEmpty = false then
      if ok : items.all (fun kv => slot kv.1 == tag) then
        some ⟨items,by
          have bytes := matched h
          rw [Nat.zero_add,wire] at bytes
          have eq : unpack a = bucket items := by
            simpa [suffix,header,bucket,tagged] using bytes
          rw [eq]
          exact bucket_exact order ne ok⟩
      else none
    else none
  else none

def bucketAt (a : ByteArray) (tag : String) : Result Entries :=
  match tryBucket a tag with
  | some items => .ok items.val
  | none => readBucket (unpack a) tag

theorem bucketAt_exact (a : ByteArray) (tag : String) :
    bucketAt a tag = readBucket (unpack a) tag := by
  unfold bucketAt
  split
  · next items _ => exact items.property.symm
  · rfl

#guard show Bool from Id.run do
  let id := address []
  let entry := [("λ/x",id)]
  let data := bucket entry
  let tag := slot "λ/x"
  return ((tryBucket (pack data) tag).map Subtype.val == some entry) &&
    (tryBucket (pack (data ++ [0])) tag).isNone &&
    (tryBucket (pack data.dropLast) tag).isNone &&
    (tryBucket (pack (bucket (entry ++ entry))) tag).isNone &&
    (tryBucket (pack data) "xx").isNone

end Tig.Packed
