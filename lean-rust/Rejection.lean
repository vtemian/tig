import SameRestart

namespace Tig

private theorem number_bound (xs : Bytes) : number xs < 256^xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    have byte := b.toNat_lt
    rw [number,List.length_cons,Nat.pow_succ]
    omega

theorem decoded_fits {xs tail s} (ok : text xs = .ok (s,tail)) : Fits s := by
  obtain ⟨_,width,n⟩ := text_consumed ok
  have bound := number_bound (xs.take 8)
  rw [n,width] at bound
  refine ⟨bound,?_⟩
  rw [text_inverse ok] at ok
  simp only [text,frame,field_exact _ _ bound] at ok
  cases valid : string? (utf8 s) with
  | none => rw [valid] at ok; contradiction
  | some value =>
    rw [valid] at ok
    simp only at ok
    split at ok
    · cases ok; rfl
    · contradiction

private theorem extend_text {xs tail s} (ok : text xs = .ok (s,tail)) (more : Bytes) :
    text (xs ++ more) = .ok (s,tail ++ more) := by
  obtain ⟨bound,decode⟩ := decoded_fits ok
  rw [text_inverse ok,List.append_assoc,text_exact _ _ bound decode]

private theorem result_step {α β} {x : Result α} {k : α → Result β} {b}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem decoded_pair {data tag items} (ok : readBucket data tag = .ok items) :
    ∃ body k v rest tail, data = tagged "bucket" body ∧
      text body = .ok (k,rest) ∧ text rest = .ok (v,tail) := by
  obtain ⟨body,tagged,rest⟩ := result_step ok
  obtain ⟨xs,read,done⟩ := result_step rest
  rw [readPairs] at read
  split at read
  · cases read; contradiction
  · obtain ⟨⟨k,after⟩,key,h⟩ := result_step read
    obtain ⟨⟨v,tail⟩,value,_⟩ := result_step h
    exact ⟨body,k,v,after,tail,tag_sound tagged,key,value⟩

-- The two decoded fields still parse if the omitted suffix is restored.
-- A true singleton has no room left after the second field.
theorem truncated {k v tag n items}
    (key : Fits k) (value : Fits v) (short : n < (bucket [(k,v)]).length) :
    readBucket ((bucket [(k,v)]).take n) tag ≠ .ok items := by
  intro ok
  obtain ⟨body,a,b,rest,tail,eq,first,second⟩ := decoded_pair ok
  let extra := (bucket [(k,v)]).drop n
  have full : (bucket [(k,v)]).take n ++ extra = bucket [(k,v)] := List.take_append_drop _ _
  rw [eq] at full
  have same : body ++ extra = frame k ++ (frame v ++ []) := by
    unfold bucket tagged at full
    rw [List.append_assoc] at full
    simpa [pairs] using List.append_cancel_left full
  have h := extend_text first extra
  rw [same,text_exact _ _ key.1 key.2] at h
  have ends := (Prod.mk.inj (Except.ok.inj h)).2
  have last := extend_text second extra
  rw [← ends,text_exact _ _ value.1 value.2] at last
  have empty := congrArg List.length (Prod.mk.inj (Except.ok.inj last)).2
  simp only [List.length_nil,List.length_append,extra,List.length_drop] at empty
  omega

private theorem invalid_tail {root prev k v tail}
    (key : Fits k) (value : Fits v)
    (bad : ∀ fuel items, readPairs root k tail fuel ≠ .ok items)
    (fuel items) : readPairs root prev (frame k ++ (frame v ++ tail)) fuel ≠ .ok items := by
  intro ok
  cases fuel with
  | zero => contradiction
  | succ n =>
    have nonempty : (frame k ++ (frame v ++ tail)).isEmpty = false := by simp [frame,field,little]
    rw [readPairs,nonempty,text_exact _ _ key.1 key.2] at ok
    cases a : entryCheck root prev k v <;> cases b : readPairs root k tail n <;>
      simp [Bind.bind,Except.bind,text_exact _ _ value.1 value.2,a,b] at ok
    exact bad _ _ b

theorem trailing {a b k v s} (first : Fits a) (second : Fits b) (key : Fits k) (value : Fits v) :
    readSnapshot (snapshot ⟨a,b,[(k,v)]⟩ ++ [0]) ≠ .ok s := by
  have bad (fuel : Nat) (items : Entries) : readPairs true k [0] fuel ≠ .ok items := by
    intro ok
    have eq := congrArg List.length (pairs_inverse ok).1
    cases items with
    | nil => simp [pairs] at eq
    | cons p tail =>
      obtain ⟨x,y⟩ := p
      simp only [pairs,List.length_cons,List.length_nil,List.length_append,frame,field,little_size] at eq
      omega
  have shape : snapshot ⟨a,b,[(k,v)]⟩ ++ [0] =
      tagged "snapshot" (frame a ++ (frame b ++ (frame k ++ (frame v ++ [0])))) := by
    simp [snapshot,pairs,tagged]
  intro ok
  rw [shape,readSnapshot,tag_exact] at ok
  generalize body : frame k ++ (frame v ++ [0]) = bytes at ok
  have failed := invalid_tail (root := true) (prev := "") key value bad
  rw [body] at failed
  cases h : readPairs true "" bytes (bytes.length+1) with
  | ok => exact failed _ _ h
  | error =>
    simp [Bind.bind,Except.bind,text_exact _ _ first.1 first.2,text_exact _ _ second.1 second.2,h] at ok
    split at ok <;> contradiction

theorem unordered {a b k v tag items}
    (first : Fits a) (second : Fits b) (key : Fits k) (value : Fits v) (bad : ¬ a < k) :
    readBucket (bucket [(a,b),(k,v)]) tag ≠ .ok items := by
  have last (fuel : Nat) (entries : Entries) :
      readPairs false a (frame k ++ (frame v ++ [])) fuel ≠ .ok entries := by
    intro ok
    cases fuel with
    | zero => contradiction
    | succ n =>
      have nonempty : (frame k ++ (frame v ++ [])).isEmpty = false := by simp [frame,field,little]
      have invalid : entryCheck false a k v = .error "invalid or unordered entry" := by
        simp [entryCheck,bad]
      rw [readPairs,nonempty,text_exact _ _ key.1 key.2] at ok
      obtain ⟨_,eq,h⟩ := result_step ok
      cases eq
      obtain ⟨_,read,h⟩ := result_step h
      rw [text_exact _ _ value.1 value.2] at read
      cases read
      obtain ⟨_,check,_⟩ := result_step h
      cases (invalid.symm.trans check)
  intro ok
  have shape : bucket [(a,b),(k,v)] =
      tagged "bucket" (frame a ++ (frame b ++ (frame k ++ (frame v ++ [])))) := by simp [bucket,pairs]
  rw [shape,readBucket,tag_exact] at ok
  have failed := invalid_tail (root := false) (prev := "") first second last
  generalize eq : frame a ++ (frame b ++ (frame k ++ (frame v ++ []))) = bytes at ok failed
  obtain ⟨_,stripRead,h⟩ := result_step ok
  cases stripRead
  obtain ⟨_,read,_⟩ := result_step h
  exact failed _ _ read

theorem missing_first {id} (blank : Fits "") (second : Fits id) (nonempty : id.isEmpty = false) :
    readSnapshot (snapshot ⟨"",id,[]⟩) = .error "invalid snapshot parent" := by
  rw [snapshot,readSnapshot,tag_exact,List.append_assoc,pairs]
  simp only [Bind.bind,Except.bind,text_exact _ _ blank.1 blank.2,text_exact _ _ second.1 second.2]
  simp [parentsOK,nonempty,show "".isEmpty = true from by decide]

end Tig
