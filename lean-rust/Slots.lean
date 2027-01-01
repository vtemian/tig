import Logical

namespace Tig.Numbered.Slots
open Dictionary

-- The numeric rule takes arbitrary bytes, including malformed UTF-8.
-- Decode an actual option so an invalid tag is distinct from "00".
private def nibble (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 65 ≤ b && b ≤ 70 then some (b.toNat - 55)
  else if 97 ≤ b && b ≤ 102 then some (b.toNat - 87)
  else none

def parse : Bytes → Option Nat
  | [a,b] => (nibble a).bind fun hi => (nibble b).map fun lo => hi * 16 + lo
  | _ => none

def tag (xs : Bytes) := String.mk (((SHA.digest xs).take 1).flatMap byteHex)
def position (xs : Bytes) := ((SHA.digest xs).headD 0).toNat

set_option maxRecDepth 4096 in
theorem slot_index_agrees (xs : Bytes) : parse (utf8 (tag xs)) = some (position xs) := by
  have all : ∀ i : Fin 256, parse (utf8 (String.mk (byteHex i.val.toUInt8))) = some i.val := by
    decide
  have width := SHA.width xs
  unfold position tag
  cases h : SHA.digest xs with
  | nil => simp [h] at width
  | cons b bs => simpa using all ⟨b.toNat,b.toNat_lt⟩

theorem compiled (key : String) : tag (utf8 key) = slot key ∧
    parse (utf8 (Packed.slotOf key)) = some (slotNumber (slot key)) := by
  have eq : tag (utf8 key) = slot key := by
    have width := SHA.width (utf8 key)
    unfold tag slot utf8 at *
    cases h : SHA.digest key.toUTF8.data.toList with
    | nil => simp [h] at width
    | cons => simp
  refine ⟨eq,?_⟩
  rw [← Packed.compiled_slot,slot_number,← eq]
  exact slot_index_agrees (utf8 key)

abbrev Items := List (Bytes × Bytes)

def edges (xs : Items) : List Edge := xs.map fun x => (position x.1,1,0)

def fits (n : Nat) (xs : Items) := !xs.isEmpty && xs.all fun x => position x.1 == n

def check (n : Nat) (xs : Items) := Permit.row ⟨1,1,1,1,2,n,edges xs⟩

theorem rescan (n xs) : (check n xs == 1) = fits n xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have nonempty : shape 2 (edges (x::xs)).length = true := by simp [shape,edges]
    have links : (edges (x::xs)).all (link 2 n) = fits n (x::xs) := by
      apply Bool.eq_iff_iff.mpr
      simp [edges,List.all_eq_true,link,fits]
    simp only [check,Permit.row,nonempty,links,Bool.true_and]
    cases fits n (x::xs) <;> rfl

def items (entries : Entries) : Items := entries.map fun x => (utf8 x.1,utf8 x.2)

theorem validated {raw key entries} (ok : readBucket raw key = .ok entries) :
    parse (utf8 key) = some (slotNumber key) ∧ check (slotNumber key) (items entries) = 1 := by
  obtain ⟨_,_,existsKey,all⟩ := bucket_inverse ok
  have aligned (x) (h : x ∈ entries) : position (utf8 x.1) = slotNumber key := by
    rw [← all x h,slot_number]
    rfl
  constructor
  · obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil _ existsKey
    rw [← all x h, Packed.compiled_slot]
    exact (compiled _).2.trans (by rw [Packed.compiled_slot])
  · apply beq_iff_eq.mp
    rw [rescan]
    simp [fits,items,existsKey,List.all_eq_true]
    exact fun a b h => aligned (a,b) h

#guard parse [48,48] == some 0
#guard parse [71,48] == none
#guard check 0 [] == 0
#guard check (position [255]) [([255],[])] == 1

end Tig.Numbered.Slots
