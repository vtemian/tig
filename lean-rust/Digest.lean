import Blocks

namespace Tig

abbrev Bytes := List UInt8
abbrev Result := Except String

namespace SHA

structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def iv : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

private def constants : Array UInt32 := #[
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotate (x n : UInt32) := (x >>> n) ||| (x <<< (32 - n))

def round (s : State) (k w : UInt32) : State :=
  let x := rotate s.a 2 ^^^ rotate s.a 13 ^^^ rotate s.a 22
  let y := rotate s.e 6 ^^^ rotate s.e 11 ^^^ rotate s.e 25
  let majority := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  let choose := (s.e &&& s.f) ^^^ (~~~s.e &&& s.g)
  let t := s.h + y + choose + k + w
  ⟨t + x + majority, s.a, s.b, s.c, s.d + t, s.e, s.f, s.g⟩

def expand (a b c d : UInt32) : UInt32 :=
  let lo := rotate b 7 ^^^ rotate b 18 ^^^ (b >>> 3)
  let hi := rotate d 17 ^^^ rotate d 19 ^^^ (d >>> 10)
  a + lo + c + hi

def schedule (block : Array UInt8) : Array UInt32 := Id.run do
  let mut w := Array.emptyWithCapacity 64
  for i in [:16] do
    let byte := fun j => (block[4*i+j]?.getD 0).toUInt32
    w := w.push ((byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3)
  for i in [:48] do
    let atWord := fun j => w[i+j]?.getD 0
    w := w.push (expand (atWord 0) (atWord 1) (atWord 9) (atWord 14))
  return w

def compress (initial : State) (block : Bytes) : State := Id.run do
  let words := schedule block.toArray
  let mut s := initial
  for i in [:64] do
    s := round s (constants[i]?.getD 0) (words[i]?.getD 0)
  return ⟨initial.a+s.a, initial.b+s.b, initial.c+s.c, initial.d+s.d,
          initial.e+s.e, initial.f+s.f, initial.g+s.g, initial.h+s.h⟩

def bigEndian (w : UInt32) : Bytes :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

def pad (xs : Bytes) : Bytes :=
  let n := xs.length
  let bits := n.toUInt64 * 8
  xs ++ ([128] : Bytes) ++ List.replicate ((119 - n % 64) % 64) (0 : UInt8) ++
    bigEndian (bits >>> 32).toUInt32 ++ bigEndian bits.toUInt32

theorem aligned (xs : Bytes) : (pad xs).length % 64 = 0 := by
  simp [pad, bigEndian]
  omega

def serialize (s : State) : Bytes :=
  [s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h].flatMap bigEndian

def digest (xs : Bytes) := serialize (blocks compress iv (pad xs)).1

theorem streaming (xs : Bytes) :
    (pad xs).foldl (pushByte compress) (iv, []) =
      ((blocks compress iv (pad xs)).1, []) := by
  rw [← blocks_stream]
  exact Prod.ext rfl (blocks_aligned compress iv _ (aligned xs))

theorem width (xs : Bytes) : (digest xs).length = 32 := by
  simp [digest, serialize, bigEndian]

end SHA

def hexDigit (n : UInt8) : Char :=
  Char.ofNat (if n < 10 then 48 + n.toNat else 87 + n.toNat)

def byteHex (b : UInt8) : List Char := [hexDigit (b >>> 4), hexDigit (b &&& 15)]

def address (xs : Bytes) := String.mk ((SHA.digest xs).flatMap byteHex)

def slot (key : String) := String.mk (byteHex ((SHA.digest key.toUTF8.data.toList).headD 0))

private theorem hex_length (bs : Bytes) : (bs.flatMap byteHex).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
                   have h : ∀ b, (byteHex b).length = 2 := fun _ => rfl
                   rw [h]; omega

theorem address_length (xs : Bytes) : (address xs).length = 64 := by
  change ((SHA.digest xs).flatMap byteHex).length = 64
  rw [hex_length, SHA.width]

theorem slot_prefix (s : String) : (address s.toUTF8.data.toList).toList.take 2 = (slot s).toList := by
  have h := SHA.width s.toUTF8.data.toList
  unfold address slot
  cases he : SHA.digest s.toUTF8.data.toList with
  | nil => simp [he] at h
  | cons b bs => simp [byteHex]

#guard address [] == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard address [97,98,99] == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard address (List.replicate 64 0) == "f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b"
#guard slot "a/b" == "c1"

end Tig
