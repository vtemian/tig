import Scan

namespace Tig.Probe

-- Only successful access to files that actually exist is required.
-- There is no condition on the result for a missing object.
def Available (dir : UInt32) (f : Files) (t : Trace) :=
  ∀ l m r, t = l ++ m ++ r → Walk dir l → Walk dir r →
    ∀ id raw answer, hexWord 64 id = true → f id = some raw →
      Script.Runs ((get id).run dir) m answer → answer = .ok (some raw)

theorem Available.within {dir f t mid} (h : Available dir f t)
    (part : Scan.Within dir t mid) : Available dir f mid := by
  obtain ⟨before,after,rfl,first,last⟩ := part
  rintro l m r rfl left right
  exact h (before ++ l) m (r ++ after) (by simp [List.append_assoc])
    (first.join left) (right.join last)

theorem Available.split {dir f a b} (h : Available dir f (a ++ b))
    (left : Walk dir a) (right : Walk dir b) : Available dir f a ∧ Available dir f b :=
  ⟨h.within ⟨[],b,rfl,.still,right⟩,h.within ⟨a,[],by simp,left,.still⟩⟩

theorem Reads.available {dir f t} (ok : Reads dir f t) : Available dir f t := by
  rintro l m r rfl left right id raw answer _ present call
  rw [List.append_assoc] at ok
  have middle := ((ok.split left).2.split (walk call)).1
  have eq := reads_refine _ (names_consistent f) call middle
  simpa [inspect,get,present] using eq.symm

-- Realize even failed probes as physical open/read/close exchanges.
-- An invalid ID or a batch hit would not have this property.
theorem Probed.physical {dir id t answer} (valid : hexWord 64 id = true)
    (got : Probed dir [] id t answer) : Script.Runs ((get id).run dir) t answer := by
  have msg : Probe.missing id = "missing object" := by
    have ne : id ≠ "journal" := by rintro rfl; contradiction
    simp [Probe.missing,ne]
  cases got with
  | invalid bad => rw [bad] at valid; contradiction
  | cached _ impossible => contradiction
  | missing fd _ _ fail =>
    simp only [get,run,Bind.bind,Script.thenDo,Script.call,Pure.pure]
    exact .ask (by simp [fail]; exact .done _)
  | denied fd _ _ absent closed =>
    simp only [get,run,Bind.bind,Script.thenDo,Script.call,Pure.pure]
    exact .ask (by simp [absent,closed,msg]; exact .done _)
  | opened fd r cl _ _ opened =>
    simp only [get,run,Bind.bind,Script.thenDo,Script.call,Pure.pure]
    apply Script.Runs.ask
    simp [opened]
    apply Script.Runs.ask
    apply Script.Runs.ask
    split <;> simp_all <;> exact .done _

-- Erase only the parse diagnostic. All inspection errors retain their
-- original text. Success and failure use the same byte witness.
def Parsed {α} (dir : UInt32) (b : Batch) (id : String)
    (parse : Bytes → Result α) (t : Trace) (out : Result α) :=
  ∃ seen, Probed dir b id t seen ∧
    match seen >>= inspected id with
    | .error e => out = .error e
    | .ok raw => out.toOption = (parse raw).toOption

theorem Decoded.forget {α dir b id t out} {parse : Bytes → Result α}
    (h : Decoded dir b id parse t out) : Parsed dir b id parse t out := by
  obtain ⟨seen,got,rfl⟩ := h
  refine ⟨seen,got,?_⟩
  cases seen >>= inspected id <;> rfl

theorem Parsed.walk {α dir b id t out} {parse : Bytes → Result α}
    (h : Parsed dir b id parse t out) : Walk dir t := by
  obtain ⟨_,got,_⟩ := h
  exact got.walk

theorem Parsed.available {α dir f id raw t value out} {parse : Bytes → Result α}
    (h : Parsed dir [] id parse t out) (files : Available dir f t)
    (obj : Backed f [] id raw) (valid : parse raw = .ok value) : out = .ok value := by
  obtain ⟨seen,got,answer⟩ := h
  have same := files [] t [] (by simp) .still .still id raw seen obj.1
    (disk_only obj) (got.physical obj.1)
  have read : (seen >>= inspected id) = .ok raw := by
    simp [same,Bind.bind,Except.bind,inspected,verified,obj.2.1]
  simp only [read,valid] at answer
  cases out with
  | error => contradiction
  | ok => cases Option.some.inj answer; rfl

theorem Decoded.available {α dir f id raw t value out} {parse : Bytes → Result α}
    (h : Decoded dir [] id parse t out) (files : Available dir f t)
    (obj : Backed f [] id raw) (valid : parse raw = .ok value) : out = .ok value :=
  h.forget.available files obj valid

theorem Decoded.root {dir f id t s out} (h : Decoded dir [] id readSnapshot t out)
    (files : Available dir f t) (auth : Authenticated f id s) : out = .ok s :=
  h.available files ⟨auth.2.1 ▸ address_valid _,auth.2.1,.inr ⟨rfl,auth.1⟩⟩ auth.2.2

theorem readable_root {dir f id t e} (h : Decoded dir [] id readSnapshot t (.error e))
    (files : Available dir f t) (tree : TreeBacked f id) : False := by
  obtain ⟨_,auth,_⟩ := tree
  cases h.root files auth

end Tig.Probe
