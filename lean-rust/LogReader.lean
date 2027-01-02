import Segments
import Journal

namespace Tig.Packed

-- A cache is determined by the rows, including the empty builder state.
-- Both equalities are erased. No file offset or last stamp is trusted.
structure Image (rs : List Row) where
  raw : ByteArray
  stamp : String
  bytes : unpack raw = encodeLog rs
  last : stamp = lastSeal "" rs

def Image.make (rs : List Row) : Image rs :=
  ⟨pack (encodeLog rs),lastSeal "" rs,unpack_pack _,rfl⟩

theorem Image.unique {rs} (x : Image rs) : x = Image.make rs := by
  cases x with
  | mk raw stamp bytes last =>
    simp [Image.make,← bytes,last]

private def trim (a : ByteArray) (stamp : String) : ByteArray :=
  a.extract 0 (a.size - (frame "" ++ frame stamp).length)

private theorem before_footer {rs} (x : Image rs) :
    unpack (trim x.raw x.stamp) = magic ++ prefixRows "" rs := by
  have full : unpack x.raw = (magic ++ prefixRows "" rs) ++
      (frame "" ++ frame x.stamp) := by
    rw [x.bytes,x.last,encodeLog,List.append_assoc]
    have ext := log_extension rs [] ""
    rw [List.append_nil,encodeRows] at ext
    rw [ext]
  have take (a : ByteArray) (n : Nat) :
      unpack (a.extract 0 n) = (unpack a).take n := by
    cases a
    simp [unpack,ByteArray.extract,ByteArray.copySlice,ByteArray.empty,
      ByteArray.emptyWithCapacity]
  rw [trim,take,← length x.raw,full,List.length_append,Nat.add_sub_cancel]
  exact List.take_left

def appendLog (a : ByteArray) (stamp : String) (r : Row) : ByteArray :=
  writeRows (trim a stamp) stamp [r]

theorem append_exact {rs} (x : Image rs) (r : Row) :
    unpack (appendLog x.raw x.stamp r) = encodeLog (rs ++ [r]) := by
  rw [appendLog,write_exact,before_footer,x.last,encodeLog,log_extension,List.append_assoc]

-- A successful scan accounts for the complete encoded suffix at this
-- cursor, including the final empty field and matching seal.
private def scanLog (a : ByteArray) (i : Nat) (prior : String) :
    Nat → Option { result : List Row × String // result.2 = lastSeal prior result.1 ∧
      suffix a i = encodeRows prior result.1 ∧ Fits "" ∧ Encodable prior result.1 }
  | 0 => none
  | fuel+1 => do
    let name ← segment a i
    let expected ← segment a name.next
    if empty : name.value.isEmpty = true then
      if footer : name.value = "" ∧ prior.isEmpty = false ∧ expected.value = prior ∧
          expected.next = a.size then
        some ⟨([],prior),rfl,by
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
        let ⟨(rs,last),final,wire,blank,checked⟩ ← scanLog a stamp.next stamp.value fuel
        have eq := (seal_bound good).2.2
        some ⟨(r::rs,last),by rw [lastSeal,← eq]; exact final,by
          rw [name.wire,expected.wire,target.wire,stamp.wire,wire,eq,encodeRows]
          simp [r,Row.command],
          blank,Bool.eq_false_iff.mpr empty,name.fits,expected.fits,target.fits,eq ▸ stamp.fits,
          eq ▸ good,eq ▸ checked⟩

def canonical (rs : List Row) : Σ rows, Image rows := ⟨rs,.make rs⟩

private def tryLog (a : ByteArray) :
    Option { result : (Σ rows, Image rows) // readLog (unpack a) = .ok result.1 } := do
  let header := pack magic
  if h : matchesAt a 0 header then
    let ⟨(rs,last),final,wire,blank,checked⟩ ← scanLog a header.size "" (a.size+1)
    have eq : unpack a = encodeLog rs := by
      have bytes := matched h
      rw [Nat.zero_add,wire] at bytes
      simpa [suffix,header,encodeLog] using bytes
    some ⟨⟨rs,⟨a,last,eq,final⟩⟩,by
      rw [eq]
      exact log_exact blank checked⟩
  else none

def logAt (a : ByteArray) : Result (Σ rows, Image rows) :=
  match tryLog a with
  | some rs => .ok rs.val
  | none => (readLog (unpack a)).map canonical

theorem logAt_exact (a : ByteArray) :
    logAt a = (readLog (unpack a)).map canonical := by
  unfold logAt
  split
  · next rs _ =>
    obtain ⟨⟨rows,image⟩,ok⟩ := rs
    conv => rhs; rw [ok]
    exact congrArg Except.ok (congrArg (Sigma.mk rows) image.unique)
  · rfl

#guard show Bool from Id.run do
  let rows : List Row := [⟨"main","",address (snapshot {})⟩,⟨"b","",address [1]⟩]
  let raw := encodeLog rows
  return ((tryLog (pack raw)).map (fun x => x.val.1) == some rows) &&
    (tryLog (pack raw.dropLast)).isNone &&
    (tryLog (pack (raw ++ [0]))).isNone &&
    (tryLog (pack (encodeLog []))).isNone

end Tig.Packed
