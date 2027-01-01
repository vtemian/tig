import CodecSummary
import WireAnswer

namespace Tig.ReaderContract
open Numbered.WireMaps RoundTrip LogCodec

-- Text is a partial cursor operation. The original slice is still
-- available on either error. Successful decoding consumes a whole field.
def problem (xs : Bytes) :=
  if (splitField xs).isOk then "invalid UTF-8" else "truncated field"

def read (xs : Bytes) : Result String × Bytes :=
  match Packed.fieldText xs with
  | .error e => (.error e,xs)
  | .ok (s,r) => (.ok s,r)

theorem exact_field {xs s r} : text xs = .ok (s,r) ↔ splitField xs = .ok (utf8 s,r) := by
  constructor
  · intro ok
    rw [text_inverse ok]
    exact field_exact _ _ (decoded_fits ok).1
  · intro ok
    simp [text,ok,decoded_utf8]

theorem smaller {xs s r} (ok : text xs = .ok (s,r)) : r.length < xs.length := by
  rw [text_inverse ok]
  simp [frame,field]
  omega

theorem reader (xs : Bytes) :
    (∃ s r, read xs = (.ok s,r) ∧ splitField xs = .ok (utf8 s,r) ∧ r.length < xs.length) ∨
    (read xs = (.error (problem xs),xs) ∧ ¬ ∃ s r, splitField xs = .ok (utf8 s,r)) := by
  rw [read,← Packed.compiled_text]
  cases eq : text xs with
  | ok pair =>
    obtain ⟨s,r⟩ := pair
    exact .inl ⟨s,r,rfl,exact_field.mp eq,smaller eq⟩
  | error e =>
    refine .inr ⟨?_,?_⟩
    · have h : e = problem xs := by
        unfold problem
        unfold text at eq
        cases given : splitField xs with
        | error msg =>
          rw [given] at eq
          cases eq
          simp only [splitField] at given
          split at given
          · contradiction
          · cases given; rfl
        | ok pair =>
          obtain ⟨bs,r⟩ := pair
          rw [given] at eq
          cases got : string? bs <;> simp only [got] at eq
          · cases eq; rfl
          · split at eq
            · contradiction
            · cases eq; rfl
      subst e; rfl
    · rintro ⟨s,r,valid⟩
      rw [← exact_field,eq] at valid
      contradiction

def word (n : Nat) (bs : Bytes) := bs.length == n && bs.all (allowed false)

set_option maxRecDepth 4096 in
private theorem digits {xs n} (ok : word n xs = true) :
    ∃ s, utf8 s = xs ∧ hexWord n s = true ∧ ascii s.data := by
  obtain ⟨len,good⟩ := Bool.and_eq_true_iff.mp ok
  let digit := fun c : Char => c.isDigit || ('a' ≤ c && c ≤ 'f')
  have check : ∀ i : Fin 256, allowed false i.val.toUInt8 = true →
      let c := Char.ofNat i.val
      String.utf8EncodeChar c = [i.val.toUInt8] ∧ digit c = true ∧ c.val.toNat ≤ 127 := by
    unfold digit; decide
  let chars := xs.map fun x => Char.ofNat x.toNat
  refine ⟨String.mk chars,?_,?_,?_⟩
  · change chars.flatMap String.utf8EncodeChar = xs
    unfold chars
    clear len ok
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨hit,more⟩ := Bool.and_eq_true_iff.mp good
      have enc : String.utf8EncodeChar (Char.ofNat x.toNat) = [x] := by
        simpa using (check ⟨x.toNat,x.toNat_lt⟩ (by simpa using hit)).1
      simp only [List.map_cons,List.flatMap_cons]
      rw [enc,ih more]; rfl
  · change (chars.length == n && chars.all digit) = true
    rw [Bool.and_eq_true,List.all_eq_true]
    refine ⟨by simpa [chars] using len,?_⟩
    intro c mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    exact (check ⟨x.toNat,x.toNat_lt⟩ (by simpa using List.all_eq_true.mp good x m)).2.1
  · intro c mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    exact (check ⟨x.toNat,x.toNat_lt⟩ (by simpa using List.all_eq_true.mp good x m)).2.2

-- The raw predecessor may be any bytes. If it is the spelling of an
-- ASCII predecessor, the same step passes the executable string check.
def slot (xs last : Bytes) : Option (Bytes × Bytes × Bytes) := do
  let (k,tail) ← (splitField xs).toOption
  let (v,r) ← (splitField tail).toOption
  if word 2 k && word 64 v && compare k last == .gt then some (k,v,r) else none

theorem slot_pair {xs last k v r} (ok : slot xs last = some (k,v,r)) :
    ∃ key value tail, text xs = .ok (key,tail) ∧ text tail = .ok (value,r) ∧
      utf8 key = k ∧ utf8 value = v ∧ compare k last = .gt ∧
      hexWord 2 key = true ∧ hexWord 64 value = true ∧ r.length < xs.length ∧
      ∀ prev, utf8 prev = last → ascii prev.data → entryCheck true prev key value = .ok () := by
  unfold slot at ok
  cases a : splitField xs with
  | error => rw [a] at ok; contradiction
  | ok one =>
    obtain ⟨x,tail⟩ := one
    cases b : splitField tail with
    | error => rw [a] at ok; simp [Except.toOption,b] at ok
    | ok two =>
      obtain ⟨y,rest⟩ := two
      simp only [a,b,Except.toOption,Bind.bind,Option.bind] at ok
      split at ok
      · next good =>
        cases ok
        obtain ⟨⟨ku,vu⟩,order⟩ := Bool.and_eq_true_iff.mp good |>.imp_left Bool.and_eq_true_iff.mp
        obtain ⟨key,first,hexK,small⟩ := digits ku
        obtain ⟨value,second,hexV,_⟩ := digits vu
        have left : text xs = .ok (key,tail) := exact_field.mpr (by rw [first]; exact a)
        have right : text tail = .ok (value,r) := exact_field.mpr (by rw [second]; exact b)
        have gt := eq_of_beq order
        refine ⟨key,value,tail,left,right,first,second,gt,hexK,hexV,
          Nat.lt_trans (smaller right) (smaller left),?_⟩
        intro prev prior valid
        rw [← first,← prior] at gt
        have lt : prev < key := by
          apply Classical.byContradiction
          intro no
          by_cases h : key < prev
          · have rev : compare (utf8 key) (utf8 prev) = .lt := lex (String.lt_iff.mp h) small valid
            rw [rev] at gt; contradiction
          · have eq := String.le_antisymm (String.not_lt.mp no) (String.not_lt.mp h)
            subst prev; simp at gt
        simp [entryCheck,lt,hexK,hexV]
      · contradiction

theorem width {xs n} (ok : count 0 "" xs xs.length = .ok n) :
    ∃ tree, readPairs true "" xs (xs.length+1) = .ok tree ∧ tree.length = n := by
  simpa using counted ok

end Tig.ReaderContract
