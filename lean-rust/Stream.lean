import Span

namespace Tig.Packed
open SHA

private theorem index (i : USize) (j : Fin 64) (fit : i.toNat+64 ≤ USize.size) :
    (i + USize.ofNat j.val).toNat = i.toNat + j.val := by
  rw [USize.toNat_add,USize.toNat_ofNat_of_lt_32 (by omega)]
  exact Nat.mod_eq_of_lt (by change _ < USize.size; omega)

-- Keep shift counts and word offsets immediate. Only enter the unboxed
-- loop for a block whose last byte fits in the native index type.
set_option compiler.extract_closed false in
private def nativeBlock (a : ByteArray) (i : USize) (s : State)
    (full : i.toNat+64 ≤ a.size) (fit : i.toNat+64 ≤ USize.size) :=
  compressWith s fun j =>
    (a.uget (i + USize.ofNat j.val) (by rw [index i j fit]; omega)).toUInt32

private theorem native_exact (a : ByteArray) (i : USize) (s : State)
    (full : i.toNat+64 ≤ a.size) (fit : i.toNat+64 ≤ USize.size) :
    nativeBlock a i s full fit = compressWith s fun j =>
      (a.get (i.toNat+j.val) (by omega)).toUInt32 := by
  apply congrArg (compressWith s)
  funext j
  change (a.get (i + USize.ofNat j.val).toNat (by rw [index i j fit]; omega)).toUInt32 = _
  simp only [index i j fit]

private def blockAt (a : ByteArray) (i : Nat) (full : i+64 ≤ a.size) (s : State) :=
  if fit : i+64 ≤ USize.size then
    have eq := USize.toNat_ofNat_of_lt' (n := i) (by omega)
    nativeBlock a (USize.ofNat i) s (by rwa [eq]) (by rwa [eq])
  else compress s ((suffix a i).take 64)

theorem block_exact (a : ByteArray) (i : Nat) (full : i+64 ≤ a.size) (s : State) :
    blockAt a i full s = compress s ((suffix a i).take 64) := by
  unfold blockAt
  split
  case isFalse => rfl
  next fit =>
    rw [native_exact]
    unfold compress
    apply congrArg (compressWith s)
    funext j
    have within : i + j.val < (unpack a).length := by rw [length]; omega
    simp only [suffix, List.getElem?_toArray,List.getElem?_take,j.isLt,
      ↓reduceIte,List.getElem?_drop,List.getElem?_eq_getElem within,Option.getD_some,
      USize.toNat_ofNat_of_lt' (n := i) (by omega)]
    cases a
    rfl

private def padding (n : Nat) : Bytes :=
  let bits := n.toUInt64 * 8
  ([128] : Bytes) ++ List.replicate ((119 - n % 64) % 64) (0 : UInt8) ++
    bigEndian (bits >>> 32).toUInt32 ++ bigEndian bits.toUInt32

private theorem leftover (a : ByteArray) (i : Nat) (le : i ≤ a.size) :
    unpack (a.extract i a.size) = suffix a i := by
  cases a with
  | mk data =>
    simp [unpack,suffix,ByteArray.extract,ByteArray.copySlice,ByteArray.empty,
      ByteArray.emptyWithCapacity,ByteArray.size] at le ⊢
    exact List.take_of_length_le (by simp)

-- Use the same proved block reader for the final one or two blocks.
-- A short path typically reaches this point with no complete block.
private def finishBlocks (a : ByteArray) (i : Nat) (s : State) : State :=
  if full : i+64 ≤ a.size then
    finishBlocks a (i+64) (blockAt a i full s)
  else s
termination_by a.size - i
decreasing_by omega

private theorem finish_exact (a : ByteArray) (i : Nat) (s : State) :
    finishBlocks a i s = (blocks compress s (suffix a i)).1 := by
  rw [finishBlocks,blocks]
  have len : ((suffix a i).take 64).length = min 64 (a.size-i) := by
    simp [suffix]
  split
  · next full =>
    rw [dif_pos (by omega),finish_exact,block_exact]
    simp only [suffix,List.drop_drop]
  · rw [dif_neg (by omega)]
termination_by a.size - i
decreasing_by omega

private def complete (tail : ByteArray) (n : Nat) : ByteArray :=
  let bits := n.toUInt64 * 8
  let zeros : ByteArray := ⟨Array.replicate ((119 - n % 64) % 64) 0⟩
  tail.push 128 ++ zeros ++ pack (bigEndian (bits >>> 32).toUInt32 ++ bigEndian bits.toUInt32)

private theorem complete_exact (a : ByteArray) (n : Nat) :
    unpack (complete a n) = unpack a ++ padding n := by
  have added (x y : ByteArray) : unpack (x ++ y) = unpack x ++ unpack y := by
    change unpack (ByteArray.append x y) = _
    cases x; cases y
    simp [unpack,ByteArray.append,ByteArray.copySlice,ByteArray.size]
  unfold complete
  simp only [added,unpack_pack]
  cases a
  simp [unpack,ByteArray.push,padding]

private def feed (a : ByteArray) (i : Nat) (s : State) : State :=
  if full : i+64 ≤ a.size then
    feed a (i+64) (blockAt a i full s)
  else
    finishBlocks (complete (a.extract i a.size) a.size) 0 s
termination_by a.size - i
decreasing_by omega

private theorem feed_exact (a : ByteArray) (i : Nat) (s : State) (le : i ≤ a.size) :
    feed a i s = (blocks compress s (suffix a i ++ padding a.size)).1 := by
  rw [feed]
  split
  · next full =>
    have enough : 64 ≤ (suffix a i).length := by rw [suffix,List.length_drop,length]; omega
    rw [blocks]
    have eq : ((suffix a i ++ padding a.size).take 64).length = 64 := by
      rw [List.take_append_of_le_length enough,List.length_take]
      omega
    rw [dif_pos eq,List.take_append_of_le_length enough,List.drop_append_of_le_length enough,
        feed_exact a (i+64) _ full,block_exact]
    simp only [suffix,List.drop_drop]
  · rw [finish_exact,suffix,List.drop_zero,complete_exact,leftover a i le]
termination_by a.size - i
decreasing_by omega

def digest (a : ByteArray) := serialize (feed a 0 iv)

theorem digest_exact (a : ByteArray) : digest a = SHA.digest (unpack a) := by
  rw [digest,feed_exact _ _ _ (Nat.zero_le _)]
  simp [SHA.digest,pad,padding,suffix]

-- Emit the eight words directly into the string. The byte-list encoder
-- stays the specification, including leading zeroes and byte order.
@[inline] private def putByte (out : String) (b : UInt8) :=
  (out.push (hexDigit (b >>> 4))).push (hexDigit (b &&& 15))

private def putWord (out : String) (w : UInt32) : String :=
  let out := putByte out (w >>> 24).toUInt8
  let out := putByte out (w >>> 16).toUInt8
  let out := putByte out (w >>> 8).toUInt8
  putByte out w.toUInt8

private theorem putWord_exact (out : String) (w : UInt32) :
    (putWord out w).data = out.data ++ (bigEndian w).flatMap byteHex := by
  simp [putWord,putByte,byteHex,bigEndian]

def printState (s : State) : String :=
  let out := putWord (putWord "" s.a) s.b
  let out := putWord (putWord out s.c) s.d
  let out := putWord (putWord out s.e) s.f
  putWord (putWord out s.g) s.h

theorem print_exact (s : State) :
    printState s = String.mk ((serialize s).flatMap byteHex) := by
  apply String.ext
  simp only [printState,putWord_exact,serialize,List.flatMap_cons,List.flatMap_nil,
    List.flatMap_append,List.append_nil,List.append_assoc]
  rfl

def addressOf (a : ByteArray) := printState (feed a 0 iv)

theorem address_exact (a : ByteArray) : addressOf a = address (unpack a) := by
  rw [addressOf,print_exact,address,← digest_exact]
  rfl

-- Each cached state is indexed by the state before its block. Reuse
-- requires exact equality of every complete block starting at offset 0.
-- A miss resumes the ordinary reader at the first differing block.
inductive Prefix : State → Type where
  | stop {s} : Prefix s
  | more {s} (chunk : ByteArray) (width : chunk.size = 64) (after : State)
      (step : after = compress s (unpack chunk)) (rest : Prefix after) : Prefix s

private def preparePrefix (a : ByteArray) (i : Nat) (s : State) : Prefix s :=
  if i+64 ≤ a.size then
    let chunk := a.extract i (i+64)
    if width : chunk.size = 64 then
      let after := blockAt chunk 0 (by omega) s
      .more chunk width after (by
        unfold after
        rw [block_exact,suffix,List.drop_zero,List.take_of_length_le (by rw [length,width]; exact Nat.le_refl _)])
        (preparePrefix a (i+64) after)
    else .stop
  else .stop
termination_by a.size - i
decreasing_by omega

def prefixOf (a : ByteArray) := preparePrefix a 0 iv

private def resume (a : ByteArray) (i : Nat) (s : State) : Prefix s → State
  | .stop => feed a i s
  | .more chunk _ after _ rest =>
    if matchesAt a i chunk then resume a (i+64) after rest
    else feed a i s

private theorem resumed (a : ByteArray) (i : Nat) (s : State) (cache : Prefix s) :
    resume a i s cache = feed a i s := by
  induction cache generalizing i with
  | stop => rfl
  | @more s chunk width after step rest ih =>
    rw [resume]
    split
    · next hit =>
      have bytes := matched hit
      have full : i+64 ≤ a.size := by
        unfold matchesAt at hit
        split at hit
        · omega
        · contradiction
      have exactBlock : blockAt a i full s = after := by
        have len : (unpack chunk).length = 64 := (length chunk).trans width
        rw [block_exact,bytes,List.take_left' len,step]
      rw [ih]
      conv => rhs; rw [feed,dif_pos full,exactBlock]
    · rfl

def cachedAddress (a : ByteArray) (cache : Prefix iv) :=
  printState (resume a 0 iv cache)

theorem cached_exact (a : ByteArray) (cache : Prefix iv) :
    cachedAddress a cache = addressOf a := by
  rw [cachedAddress,resumed]
  rfl

#guard show Bool from Id.run do
  let base := List.replicate 192 (42 : UInt8)
  let hint := prefixOf (pack base)
  return [base,base.take 63,base.take 64,base ++ [1],base.set 0 11,base.set 63 12,
      base.set 64 13,base.set 130 14].all fun xs =>
    cachedAddress (pack xs) hint == address xs

-- Callers can reason by reduction to the list specification.
def addressBytes (a : ByteArray) := address (unpack a)

@[csimp] theorem compiled_address : addressBytes = addressOf :=
  funext fun a => (address_exact a).symm

-- Lists produced by the encoders still need one packing pass. Hash the
-- full blocks there too, including object staging and journal seals.
def addressList (xs : Bytes) := addressOf (pack xs)

@[csimp] theorem compiled_list : address = addressList := by
  funext xs
  rw [addressList,address_exact,unpack_pack]

-- The slot uses just the leading byte of the first big-endian word.
def slotOf (key : String) :=
  putByte "" (((feed key.toUTF8 0 iv).a >>> 24).toUInt8)

@[csimp] theorem compiled_slot : slot = slotOf := by
  funext key
  change _ = String.mk (byteHex ((digest key.toUTF8).headD 0))
  rw [digest_exact]
  rfl

#guard addressOf (pack (List.replicate 64 0)) ==
  "f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b"

end Tig.Packed
