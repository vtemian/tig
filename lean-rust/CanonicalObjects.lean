import Canonical

namespace Tig

def Checked (root : Bool) (prev : String) : Entries → Prop
  | [] => True
  | (key,id) :: more => entryCheck root prev key id = .ok () ∧ Checked root key more

theorem pairs_inverse {root prev data fuel items}
    (ok : readPairs root prev data fuel = .ok items) :
    data = pairs items ∧ Checked root prev items := by
  induction fuel generalizing prev data items with
  | zero => contradiction
  | succ n ih =>
    rw [readPairs] at ok
    split at ok
    · next empty =>
      cases ok
      exact ⟨List.isEmpty_iff.mp empty, trivial⟩
    · cases k : text data with
      | error => simp [k,Bind.bind,Except.bind] at ok
      | ok pair =>
        obtain ⟨key,tail⟩ := pair
        cases v : text tail with
        | error => simp [k,v,Bind.bind,Except.bind] at ok
        | ok pair =>
          obtain ⟨value,rest⟩ := pair
          cases valid : entryCheck root prev key value with
          | error => simp [k,v,valid,Bind.bind,Except.bind] at ok
          | ok u =>
            cases more : readPairs root key rest n with
            | error => simp [k,v,valid,more,Bind.bind,Except.bind] at ok
            | ok xs =>
              simp [k,v,valid,more,Bind.bind,Except.bind,pure,Except.pure] at ok
              cases ok
              have inv := ih more
              exact ⟨by rw [text_inverse k, text_inverse v, inv.1, pairs, List.append_assoc],
                     valid, inv.2⟩

theorem bucket_inverse {xs tag items} (ok : readBucket xs tag = .ok items) :
    xs = bucket items ∧ Checked false "" items ∧ items ≠ [] ∧
      ∀ p ∈ items, slot p.1 = tag := by
  cases t : strip "bucket" xs with
  | error => simp [readBucket,t,Bind.bind,Except.bind] at ok
  | ok data =>
    cases m : readPairs false "" data (data.length+1) with
    | error => simp [readBucket,t,m,Bind.bind,Except.bind] at ok
    | ok entries =>
      simp [readBucket,t,m,Bind.bind,Except.bind,pure,Except.pure] at ok
      split at ok
      · contradiction
      · split at ok
        · contradiction
        · cases ok
          obtain ⟨eq,check⟩ := pairs_inverse m
          refine ⟨by rw [tag_sound t,eq]; rfl,check,?_,?_⟩ <;> simp_all <;> assumption

theorem snapshot_inverse {xs s} (ok : readSnapshot xs = .ok s) :
    xs = snapshot s ∧ parentsOK s.first s.second ∧ Checked true "" s.tree := by
  cases t : strip "snapshot" xs with
  | error => simp [readSnapshot,t,Bind.bind,Except.bind] at ok
  | ok body =>
    cases a : text body with
    | error => simp [readSnapshot,t,a,Bind.bind,Except.bind] at ok
    | ok pair =>
      obtain ⟨first,tail⟩ := pair
      cases b : text tail with
      | error => simp [readSnapshot,t,a,b,Bind.bind,Except.bind] at ok
      | ok pair =>
        obtain ⟨second,data⟩ := pair
        simp [readSnapshot,t,a,b,Bind.bind,Except.bind,pure,Except.pure] at ok
        split at ok
        · contradiction
        · next h =>
          cases m : readPairs true "" data (data.length+1) with
          | error => simp [m] at ok
          | ok items =>
            simp [m] at ok
            cases ok
            have inv := pairs_inverse m
            exact ⟨by rw [tag_sound t,text_inverse a,text_inverse b,inv.1]; simp [snapshot],
                   by simpa using h,inv.2⟩

end Tig
