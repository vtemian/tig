import RoundTrip
import Diagnostic

namespace Tig.CodecSummary
open Numbered.Realize RoundTrip

-- Strengthen the success-only count theorem to preserve every error
-- as well, whenever each input byte supplies one unit of fuel.
theorem count_exact (start : Nat) (prev : String) (data : Bytes) (fuel : Nat)
    (room : data.length ≤ fuel) :
    count start prev data fuel =
      (readPairs true prev data (fuel+1)).map (fun xs => start + xs.length) := by
  induction fuel generalizing start prev data with
  | zero =>
    have empty : data = [] := by simpa using room
    subst data
    rfl
  | succ n ih =>
    rw [count,readPairs]
    split
    · rfl
    cases a : text data with
    | error => rfl
    | ok pair =>
      obtain ⟨k,tail⟩ := pair
      simp only [Bind.bind,Except.bind]
      cases b : text tail with
      | error => rfl
      | ok pair =>
        obtain ⟨v,rest⟩ := pair
        simp only
        cases c : entryCheck true prev k v with
        | error => rfl
        | ok =>
          have small : rest.length ≤ n := by
            rw [text_inverse a,text_inverse b] at room
            simp only [frame,field,List.length_append,little_size] at room
            omega
          simp only [ih _ _ _ small]
          cases readPairs true k rest (n+1) with
          | error => rfl
          | ok xs =>
            change Except.ok (start + 1 + xs.length) = Except.ok (start + ((k,v)::xs).length)
            rw [List.length_cons,Nat.add_assoc,Nat.add_comm 1]

-- The count-only reference check and the executable full read agree
-- on both parents, width and any failure, including trailing bytes.
def summary (xs : Bytes) : Result (String × String × Nat) := do
  let body ← strip "snapshot" xs
  let (x,tail) ← text body
  let (y,data) ← text tail
  if !parentsOK x y then throw "invalid snapshot parent"
  return (x,y,← count 0 "" data data.length)

def project (s : Snapshot) := (s.first,s.second,s.tree.length)

theorem exact_result (xs : Bytes) :
    summary xs = (readSnapshot xs).map project := by
  rw [summary,readSnapshot]
  cases strip "snapshot" xs with
  | error => rfl
  | ok body =>
    simp only [Bind.bind,Except.bind]
    cases text body with
    | error => rfl
    | ok pair =>
      obtain ⟨x,tail⟩ := pair
      simp only
      cases text tail with
      | error => rfl
      | ok pair =>
        obtain ⟨y,data⟩ := pair
        simp only
        split
        · rfl
        simp only [pure,Except.pure,count_exact 0 "" data data.length (Nat.le_refl _)]
        cases readPairs true "" data (data.length+1) with
        | error => rfl
        | ok xs => simp [Except.map,project]

private theorem rejects {r : Result Entries} (bad : ∀ xs, r ≠ .ok xs) : r.isOk = false := by
  cases r with
  | error => rfl
  | ok xs => exact False.elim (bad xs rfl)

private theorem sample_path : validPath "a/λ" = true := by
  simp (config := { decide := true }) only [validPath,String.splitOn,String.splitOnAux,↓reduceIte]
  all_goals decide

-- Arbitrary valid ID at the argument of check_bucket. Keep the
-- concrete concatenations, including the repeated and decreasing pair.
theorem check_bucket {id} (valid : hexWord 64 id = true) :
    let k := "a/λ"
    let items := [(k,id)]
    let bytes := bucket items
    readBucket bytes (slot k) = .ok items ∧
    rawBucket bytes = .ok items ∧
    (rawBucket bytes).map bucket = .ok bytes ∧
    (∀ n < bytes.length, (rawBucket (bytes.take n)).isOk = false) ∧
    (rawBucket (bytes ++ pairs items)).isOk = false ∧
    (rawBucket (bytes ++ frame "a" ++ frame id)).isOk = false := by
  have name := short_strings "a/λ" (by decide)
  have size := short_strings id (by rw [eq_of_beq (Bool.and_eq_true_iff.mp valid).1]; decide)
  have cli := sample_bucket name sample_path (by decide) valid
  have parsed := (validated ((canonical _ _ _).mpr cli)).1
  refine ⟨cli,parsed,?_,fun n short => rejects (fun _ => RoundTrip.truncated name size short),?_,?_⟩
  · rw [parsed]; rfl
  · have eq : bucket [("a/λ",id)] ++ pairs [("a/λ",id)] = bucket [("a/λ",id),("a/λ",id)] := by
      simp [bucket,tagged,pairs]
    rw [eq]
    exact rejects (fun _ => RoundTrip.unordered name size name size (String.lt_irrefl _))
  · have eq : bucket [("a/λ",id)] ++ frame "a" ++ frame id = bucket [("a/λ",id),("a",id)] := by
      simp [bucket,tagged,pairs]
    rw [eq]
    exact rejects (fun _ => RoundTrip.unordered name size (short_strings "a" (by decide)) size (by decide))

private theorem map_ok (r : Result Snapshot) : (r.map project).isOk = r.isOk := by
  cases r <;> rfl

theorem check_root {k id} (key : hexWord 2 k = true) (valid : hexWord 64 id = true) :
    let s : Snapshot := ⟨id,"",[(k,id)]⟩
    let bytes := snapshot s
    (readSnapshot (snapshot ⟨"",id,[]⟩)).isOk = false ∧
    readSnapshot bytes = .ok s ∧ (readSnapshot bytes).map snapshot = .ok bytes ∧
    summary bytes = .ok (id,"",s.tree.length) ∧ (readSnapshot (bytes ++ [0])).isOk = false ∧
    (summary (bytes ++ [0])).isOk = false := by
  obtain ⟨parents,read,bad⟩ := sample_root key valid
  refine ⟨parents,read,?_,?_,bad,?_⟩
  · rw [read]; rfl
  · rw [exact_result,read]; rfl
  · rw [exact_result,map_ok]; exact bad

theorem requires :
    let bytes := tagged "blob" [0,255,17]
    let id := address bytes
    hexWord 64 id = true ∧ hexWord 2 (slot "a/λ") = true ∧
      hexWord 64 (address (bucket [("a/λ",id)])) = true :=
  ⟨address_valid _,slot_valid _,address_valid _⟩

end Tig.CodecSummary
