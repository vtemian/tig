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

@[inline] private def rotate (x n : UInt32) := (x >>> n) ||| (x <<< (32 - n))

@[inline] def round (s : State) (k w : UInt32) : State :=
  let x := rotate s.a 2 ^^^ rotate s.a 13 ^^^ rotate s.a 22
  let y := rotate s.e 6 ^^^ rotate s.e 11 ^^^ rotate s.e 25
  let majority := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  let choose := (s.e &&& s.f) ^^^ (~~~s.e &&& s.g)
  let t := s.h + y + choose + k + w
  ⟨t + x + majority, s.a, s.b, s.c, s.d + t, s.e, s.f, s.g⟩

@[inline] def expand (a b c d : UInt32) : UInt32 :=
  let lo := rotate b 7 ^^^ rotate b 18 ^^^ (b >>> 3)
  let hi := rotate d 17 ^^^ rotate d 19 ^^^ (d >>> 10)
  a + lo + c + hi

-- A fixed-size SHA-256 block. Bind each schedule word exactly once.
-- Every input index is checked here, independently of the storage type.
-- The straight-line rounds use the same UInt32 equations on both paths.
@[inline] def compressWith (initial : State) (byte : Fin 64 → UInt32) : State :=
  -- Rounds 0 through 15
  let w0 := (byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3
  let s := round initial 0x428a2f98 w0
  let w1 := (byte 4 <<< 24) ||| (byte 5 <<< 16) ||| (byte 6 <<< 8) ||| byte 7
  let s := round s 0x71374491 w1
  let w2 := (byte 8 <<< 24) ||| (byte 9 <<< 16) ||| (byte 10 <<< 8) ||| byte 11
  let s := round s 0xb5c0fbcf w2
  let w3 := (byte 12 <<< 24) ||| (byte 13 <<< 16) ||| (byte 14 <<< 8) ||| byte 15
  let s := round s 0xe9b5dba5 w3
  let w4 := (byte 16 <<< 24) ||| (byte 17 <<< 16) ||| (byte 18 <<< 8) ||| byte 19
  let s := round s 0x3956c25b w4
  let w5 := (byte 20 <<< 24) ||| (byte 21 <<< 16) ||| (byte 22 <<< 8) ||| byte 23
  let s := round s 0x59f111f1 w5
  let w6 := (byte 24 <<< 24) ||| (byte 25 <<< 16) ||| (byte 26 <<< 8) ||| byte 27
  let s := round s 0x923f82a4 w6
  let w7 := (byte 28 <<< 24) ||| (byte 29 <<< 16) ||| (byte 30 <<< 8) ||| byte 31
  let s := round s 0xab1c5ed5 w7
  let w8 := (byte 32 <<< 24) ||| (byte 33 <<< 16) ||| (byte 34 <<< 8) ||| byte 35
  let s := round s 0xd807aa98 w8
  let w9 := (byte 36 <<< 24) ||| (byte 37 <<< 16) ||| (byte 38 <<< 8) ||| byte 39
  let s := round s 0x12835b01 w9
  let w10 := (byte 40 <<< 24) ||| (byte 41 <<< 16) ||| (byte 42 <<< 8) ||| byte 43
  let s := round s 0x243185be w10
  let w11 := (byte 44 <<< 24) ||| (byte 45 <<< 16) ||| (byte 46 <<< 8) ||| byte 47
  let s := round s 0x550c7dc3 w11
  let w12 := (byte 48 <<< 24) ||| (byte 49 <<< 16) ||| (byte 50 <<< 8) ||| byte 51
  let s := round s 0x72be5d74 w12
  let w13 := (byte 52 <<< 24) ||| (byte 53 <<< 16) ||| (byte 54 <<< 8) ||| byte 55
  let s := round s 0x80deb1fe w13
  let w14 := (byte 56 <<< 24) ||| (byte 57 <<< 16) ||| (byte 58 <<< 8) ||| byte 59
  let s := round s 0x9bdc06a7 w14
  let w15 := (byte 60 <<< 24) ||| (byte 61 <<< 16) ||| (byte 62 <<< 8) ||| byte 63
  let s := round s 0xc19bf174 w15
  -- Rounds 16 through 31
  let w16 := expand w0 w1 w9 w14
  let s := round s 0xe49b69c1 w16
  let w17 := expand w1 w2 w10 w15
  let s := round s 0xefbe4786 w17
  let w18 := expand w2 w3 w11 w16
  let s := round s 0x0fc19dc6 w18
  let w19 := expand w3 w4 w12 w17
  let s := round s 0x240ca1cc w19
  let w20 := expand w4 w5 w13 w18
  let s := round s 0x2de92c6f w20
  let w21 := expand w5 w6 w14 w19
  let s := round s 0x4a7484aa w21
  let w22 := expand w6 w7 w15 w20
  let s := round s 0x5cb0a9dc w22
  let w23 := expand w7 w8 w16 w21
  let s := round s 0x76f988da w23
  let w24 := expand w8 w9 w17 w22
  let s := round s 0x983e5152 w24
  let w25 := expand w9 w10 w18 w23
  let s := round s 0xa831c66d w25
  let w26 := expand w10 w11 w19 w24
  let s := round s 0xb00327c8 w26
  let w27 := expand w11 w12 w20 w25
  let s := round s 0xbf597fc7 w27
  let w28 := expand w12 w13 w21 w26
  let s := round s 0xc6e00bf3 w28
  let w29 := expand w13 w14 w22 w27
  let s := round s 0xd5a79147 w29
  let w30 := expand w14 w15 w23 w28
  let s := round s 0x06ca6351 w30
  let w31 := expand w15 w16 w24 w29
  let s := round s 0x14292967 w31
  -- Rounds 32 through 47
  let w32 := expand w16 w17 w25 w30
  let s := round s 0x27b70a85 w32
  let w33 := expand w17 w18 w26 w31
  let s := round s 0x2e1b2138 w33
  let w34 := expand w18 w19 w27 w32
  let s := round s 0x4d2c6dfc w34
  let w35 := expand w19 w20 w28 w33
  let s := round s 0x53380d13 w35
  let w36 := expand w20 w21 w29 w34
  let s := round s 0x650a7354 w36
  let w37 := expand w21 w22 w30 w35
  let s := round s 0x766a0abb w37
  let w38 := expand w22 w23 w31 w36
  let s := round s 0x81c2c92e w38
  let w39 := expand w23 w24 w32 w37
  let s := round s 0x92722c85 w39
  let w40 := expand w24 w25 w33 w38
  let s := round s 0xa2bfe8a1 w40
  let w41 := expand w25 w26 w34 w39
  let s := round s 0xa81a664b w41
  let w42 := expand w26 w27 w35 w40
  let s := round s 0xc24b8b70 w42
  let w43 := expand w27 w28 w36 w41
  let s := round s 0xc76c51a3 w43
  let w44 := expand w28 w29 w37 w42
  let s := round s 0xd192e819 w44
  let w45 := expand w29 w30 w38 w43
  let s := round s 0xd6990624 w45
  let w46 := expand w30 w31 w39 w44
  let s := round s 0xf40e3585 w46
  let w47 := expand w31 w32 w40 w45
  let s := round s 0x106aa070 w47
  -- Rounds 48 through 63
  let w48 := expand w32 w33 w41 w46
  let s := round s 0x19a4c116 w48
  let w49 := expand w33 w34 w42 w47
  let s := round s 0x1e376c08 w49
  let w50 := expand w34 w35 w43 w48
  let s := round s 0x2748774c w50
  let w51 := expand w35 w36 w44 w49
  let s := round s 0x34b0bcb5 w51
  let w52 := expand w36 w37 w45 w50
  let s := round s 0x391c0cb3 w52
  let w53 := expand w37 w38 w46 w51
  let s := round s 0x4ed8aa4a w53
  let w54 := expand w38 w39 w47 w52
  let s := round s 0x5b9cca4f w54
  let w55 := expand w39 w40 w48 w53
  let s := round s 0x682e6ff3 w55
  let w56 := expand w40 w41 w49 w54
  let s := round s 0x748f82ee w56
  let w57 := expand w41 w42 w50 w55
  let s := round s 0x78a5636f w57
  let w58 := expand w42 w43 w51 w56
  let s := round s 0x84c87814 w58
  let w59 := expand w43 w44 w52 w57
  let s := round s 0x8cc70208 w59
  let w60 := expand w44 w45 w53 w58
  let s := round s 0x90befffa w60
  let w61 := expand w45 w46 w54 w59
  let s := round s 0xa4506ceb w61
  let w62 := expand w46 w47 w55 w60
  let s := round s 0xbef9a3f7 w62
  let w63 := expand w47 w48 w56 w61
  let s := round s 0xc67178f2 w63
  ⟨initial.a+s.a, initial.b+s.b, initial.c+s.c, initial.d+s.d,
   initial.e+s.e, initial.f+s.f, initial.g+s.g, initial.h+s.h⟩

def compress (initial : State) (block : Bytes) : State :=
  let bytes := block.toArray
  compressWith initial fun i => (bytes[i.val]?.getD 0).toUInt32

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
