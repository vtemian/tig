import Digest

namespace Tig

def utf8 (s : String) : Bytes := s.toUTF8.data.toList
def string? (xs : Bytes) := String.fromUTF8? ⟨xs.toArray⟩

def hexWord (n : Nat) (s : String) : Bool :=
  s.length == n && s.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

def validRef (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 128 && s.toList.all fun c =>
    c.isAlphanum || "_./-".toList.contains c

def validPath (s : String) : Bool :=
  !s.toList.contains (Char.ofNat 0) && (s.splitOn "/").all fun k =>
    !k.isEmpty && k != "." && k != ".."

def little : Nat → Nat → Bytes
  | 0, _ => []
  | n+1, x => x.toUInt8 :: little n (x / 256)

def number : Bytes → Nat
  | [] => 0
  | b::bs => b.toNat + 256 * number bs

@[simp] theorem little_size (n x : Nat) : (little n x).length = n := by
  induction n generalizing x <;> simp_all [little]

theorem little_exact (n x : Nat) (h : x < 256^n) : number (little n x) = x := by
  induction n generalizing x with
  | zero => simp [little, number]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    simp only [little, number, ih (x / 256) (by omega), UInt8.toNat_ofNat']
    omega

def field (xs : Bytes) := little 8 xs.length ++ xs
def frame (s : String) := field (utf8 s)

def splitField (xs : Bytes) : Result (Bytes × Bytes) :=
  let word := xs.take 8
  let body := xs.drop 8
  let n := number word
  let value := body.take n
  if word.length = 8 ∧ value.length = n then .ok (value, body.drop n)
  else .error "truncated field"

theorem field_exact (xs tail : Bytes) (h : xs.length < 2^64) :
    splitField (field xs ++ tail) = .ok (xs, tail) := by
  unfold field splitField
  rw [List.append_assoc]
  have size := little_size 8 xs.length
  have num : number (little 8 xs.length) = xs.length := little_exact _ _ h
  simp [List.take_left' size, List.drop_left' size, num]

-- An accepted decoded string is bound to the exact bytes used for sealing.
def text (xs : Bytes) : Result (String × Bytes) :=
  match splitField xs with
  | .error e => .error e
  | .ok (bs, rest) =>
    match string? bs with
    | some s => if utf8 s = bs then .ok (s, rest) else .error "invalid UTF-8"
    | none => .error "invalid UTF-8"

theorem text_exact (s : String) (tail : Bytes)
    (bound : (utf8 s).length < 2^64) (valid : string? (utf8 s) = some s) :
    text (frame s ++ tail) = .ok (s, tail) := by
  simp [text, frame, field_exact _ _ bound, valid]

theorem text_consumed {xs rest : Bytes} {s : String} (ok : text xs = .ok (s,rest)) :
    xs = xs.take 8 ++ utf8 s ++ rest ∧ (xs.take 8).length = 8 ∧
    number (xs.take 8) = (utf8 s).length := by
  generalize he : splitField xs = ans at ok
  unfold text at ok
  rw [he] at ok
  cases ans with
  | error => contradiction
  | ok pair =>
    rcases pair with ⟨bs, tail⟩
    simp only at ok
    split at ok
    · split at ok
      · next h =>
        cases ok
        rw [h]
        simp only [splitField] at he
        split at he
        · next good =>
          cases he
          exact ⟨by rw [List.append_assoc, List.take_append_drop, List.take_append_drop],
                 good.1, good.2.symm⟩
        · contradiction
      · contradiction
    · contradiction

def tagged (kind : String) (data : Bytes) := utf8 kind ++ ([0] : Bytes) ++ data

def strip (kind : String) (data : Bytes) : Result Bytes :=
  let tag := tagged kind []
  if data.take tag.length = tag then .ok (data.drop tag.length)
  else .error ("expected " ++ kind)

theorem tag_exact (kind : String) (data : Bytes) :
    strip kind (tagged kind data) = .ok data := by
  simp only [strip, tagged, List.append_nil, List.take_left, List.drop_left, ↓reduceIte]

theorem tag_sound {kind : String} {xs data : Bytes} (ok : strip kind xs = .ok data) :
    xs = tagged kind data := by
  simp only [strip] at ok
  split at ok
  · next h =>
    cases ok
    have e := List.take_append_drop (tagged kind []).length xs
    rw [h] at e
    simpa [tagged] using e.symm
  · contradiction

#guard validPath "src/λ" && !validPath "../bad" && !validPath "/bad" && !validPath "x//y"
#guard validRef "../branch" && !validRef "bad name"
#guard (match text (frame "🌱" ++ ([0] : Bytes)) with | .ok (s, [0]) => s == "🌱" | _ => false)

end Tig
