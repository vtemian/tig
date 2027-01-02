import Realize
import Unicode

namespace Tig.RoundTrip
open Numbered Numbered.Realize
attribute [local instance] probeLaws

theorem size {n : Nat} (fits : n < 2^64) : number (little 8 n) = n :=
  little_exact _ _ fits

theorem split_at (xs ys : Bytes) :
    (xs ++ ys).take xs.length = xs ∧ (xs ++ ys).drop xs.length = ys :=
  ⟨List.take_left,List.drop_left⟩

def removeTag (tag bytes : Bytes) : Option Bytes :=
  if bytes.take tag.length = tag then some (bytes.drop tag.length) else none

theorem remove (tag bytes : Bytes) : removeTag tag (tag ++ bytes) = some bytes := by
  simp [removeTag]

theorem tag_reader (kind : String) (bytes : Bytes) :
    (strip kind bytes).toOption = removeTag (tagged kind []) bytes := by
  simp only [strip,removeTag]
  split <;> rfl

theorem finish (out value rest : Bytes) :
    (out ++ little 8 value.length ++ value) ++ rest = out ++ (field value ++ rest) := by
  simp [field]

-- Count independently, discarding entries as we go. The initial counter
-- and previous key are arbitrary. A zero budget still accepts empty input.
def count (start : Nat) (prev : String) (input : Bytes) : Nat → Result Nat
  | 0 => if input.isEmpty then .ok start else .error "truncated field"
  | n+1 =>
    if input.isEmpty then .ok start
    else do
      let (key,tail) ← text input
      let (value,rest) ← text tail
      entryCheck true prev key value
      count (start+1) key rest n

theorem counted {n start prev input fuel} (ok : count start prev input fuel = .ok n) :
    ∃ tree, readPairs true prev input (fuel+1) = .ok tree ∧ start + tree.length = n := by
  induction fuel generalizing prev start input with
  | zero =>
    rw [count] at ok
    split at ok
    · next emp => cases ok; exact ⟨[],by rw [readPairs,if_pos emp],rfl⟩
    · contradiction
  | succ fuel ih =>
    rw [count] at ok
    split at ok
    · next emp => cases ok; exact ⟨[],by rw [readPairs,if_pos emp],rfl⟩
    · next ne =>
      obtain ⟨⟨k,tail⟩,key,h⟩ := result_step ok
      obtain ⟨⟨v,rest⟩,value,h⟩ := result_step h
      obtain ⟨_,check,next⟩ := result_step h
      obtain ⟨tree,read,eq⟩ := ih next
      refine ⟨(k,v)::tree,?_,by rw [List.length_cons]; omega⟩
      rw [readPairs,if_neg ne,key]
      simp [Bind.bind,Except.bind,value,check,read,pure,Except.pure]

theorem bucket_roundtrip {entries} (order : Ordered false "" entries) (ne : entries ≠ []) :
    rawBucket (bucket entries) = .ok entries := by
  rw [rawBucket,bucket,tag_exact]
  simp [Bind.bind,Except.bind,pure,Except.pure,pairs_exact order (budget entries),ne]

theorem bucket_slot {entries key n} (order : Ordered false "" entries) (ne : entries ≠ [])
    (parsed : Slots.parse key = some n) (fits : Slots.fits n (Slots.items entries) = true) :
    validate (bucket entries) key = some entries := by
  simp [validate,bucket_roundtrip order ne,parsed,fits]

theorem bucket_exact {entries got} (small : (bucket entries).length < 2^64)
    (ok : rawBucket (bucket entries) = .ok got) : Ordered false "" entries ∧ got = entries := by
  obtain ⟨bytes,order,_⟩ := decoded ok
  have eq := bucket_equal utf8_injective bytes small
  exact ⟨eq.symm ▸ order,eq.symm⟩

theorem ordered_snapshot {raw s} (ok : readSnapshot raw = .ok s) :
    Ordered true "" s.tree := by
  obtain ⟨body,_,h⟩ := result_step ok
  obtain ⟨⟨first,tail⟩,_,h⟩ := result_step h
  obtain ⟨⟨second,data⟩,_,h⟩ := result_step h
  simp only [pure_bind,Ordinary.thrown] at h
  split at h
  · cases h
  obtain ⟨entries,read,out⟩ := result_step h
  cases out
  exact ordered_pairs read

theorem snapshot_exact {s got} (small : (snapshot s).length < 2^64)
    (ok : readSnapshot (snapshot s) = .ok got) : Ordered true "" s.tree ∧ got = s := by
  have eq := snapshot_equal utf8_injective (snapshot_inverse ok).1 small
  exact ⟨eq.symm ▸ ordered_snapshot ok,eq.symm⟩

-- For rejection use the slot-independent parser. Compare one field
-- at a time, so no length bound on the entire object is needed.
private theorem peel {a b left right} (x : Fits a) (y : Fits b)
    (eq : frame a ++ left = frame b ++ right) : a = b ∧ left = right := by
  have same := congrArg text eq
  rw [text_exact _ _ x.1 x.2,text_exact _ _ y.1 y.2] at same
  exact Prod.mk.inj (Except.ok.inj same)

private theorem pair {raw got k v extra rest} (ok : rawBucket raw = .ok got)
    (key : Fits k) (value : Fits v)
    (full : raw ++ extra = tagged "bucket" (frame k ++ (frame v ++ rest))) :
    ∃ tail, got = (k,v)::tail ∧ Ordered false k tail ∧ pairs tail ++ extra = rest := by
  obtain ⟨rfl,order,ne,_⟩ := decoded ok
  rcases got with _ | ⟨⟨a,b⟩,tail⟩
  · contradiction
  obtain ⟨first,second,_,more⟩ := order
  unfold bucket tagged at full
  rw [List.append_assoc] at full
  have same := List.append_cancel_left full
  simp only [pairs,List.append_assoc] at same
  obtain ⟨rfl,h⟩ := peel first key same
  obtain ⟨rfl,last⟩ := peel second value h
  exact ⟨tail,rfl,more,last⟩

theorem truncated {k v n got} (key : Fits k) (value : Fits v)
    (short : n < (bucket [(k,v)]).length) :
    rawBucket ((bucket [(k,v)]).take n) ≠ .ok got := by
  intro ok
  obtain ⟨tail,_,_,last⟩ := pair ok key value (extra := (bucket [(k,v)]).drop n)
    (rest := []) (by rw [List.take_append_drop]; simp [bucket,pairs])
  have empty := congrArg List.length last
  simp only [List.length_append,List.length_drop,List.length_nil] at empty
  omega

theorem unordered {a b k v got} (first : Fits a) (second : Fits b) (key : Fits k)
    (value : Fits v) (bad : ¬ a < k) : rawBucket (bucket [(a,b),(k,v)]) ≠ .ok got := by
  intro ok
  obtain ⟨tail,_,order,rest⟩ := pair ok first second (extra := []) (rest := frame k ++ frame v)
    (by simp [bucket,pairs])
  rcases tail with _ | ⟨⟨x,y⟩,tail⟩
  · simp [pairs,frame,field,little] at rest
  obtain ⟨left,right,check,_⟩ := order
  simp only [pairs,List.append_assoc,List.append_nil] at rest
  obtain ⟨rfl,next⟩ := peel left key rest
  obtain ⟨rfl,_⟩ := peel right value (next.trans (List.append_nil _).symm)
  simp [entryCheck,bad] at check

end Tig.RoundTrip
