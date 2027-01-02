import Rebuilt

namespace Tig.Continuity
open Numbered

inductive Family (f : Probe.Files) (j : Journal) : String → Prop where
  | node {id s} : seen j id = true → Authenticated f id s →
      (s.first ≠ "" → Family f j s.first) → (s.second ≠ "" → Family f j s.second) →
      Family f j id

def Complete (f : Probe.Files) (j : Journal) :=
  ∀ id, seen j id = true → Family f j id

def ObservedRow (a : Dictionary) (f : Probe.Files) (e : Entry) :=
  ∃ id s, a.lookup (utf8 id) = some e.next ∧ Authenticated f id s ∧
    a.lookup (utf8 s.first) = some e.first ∧ a.lookup (utf8 s.second) = some e.second ∧
    e.kind = 3 ∧ e.width = s.tree.length

theorem locate {a : Dictionary} (seed : a.Seeded) {bs rest id} (all : a.Covers bs)
    (present : seen (history bs ++ rest) id = true) (missing : seen rest id = false) :
    ∃ i, a.lookup (utf8 id) = some i ∧ published i (entries (a.index seed) bs) ≠ 0 := by
  have found : seen (history bs) id = true := by
    unfold seen at missing present ⊢
    simpa only [List.any_append,missing,Bool.or_false] using present
  have named : a.Named id := by
    clear present
    induction bs with
    | nil => contradiction
    | cons b bs ih =>
      change ((bindEvent b).next == id || seen (history bs) id) = true at found
      rcases Bool.or_eq_true_iff.mp found with h | h
      · rw [← eq_of_beq h]
        exact all _ (by simp [Dictionary.symbols])
      · exact ih (fun s m => all s (by simp [Dictionary.symbols,m])) h
  refine ⟨(a.index seed).id id,named.assigned.1,?_⟩
  rw [published_exact,if_pos found]
  exact (a.index seed).positive id

-- Work backwards to the first occurrence. A later branch can reuse the
-- same ID and therefore need not repeat either parent in its CAS fields.
theorem family {a : Dictionary} {f j rs} (seed : a.Seeded)
    (observed : ∀ e ∈ rs, ObservedRow a f e) (ok : audit rs = true)
    (known : ∀ id i, a.lookup (utf8 id) = some i → published i rs ≠ 0 → seen j id = true)
    {id i} (named : a.lookup (utf8 id) = some i) (present : published i rs ≠ 0) :
    Family f j id := by
  induction rs generalizing id i with
  | nil => contradiction
  | cons e rs ih =>
    obtain ⟨step,old⟩ := Log.split_row ok
    have prior := @ih (fun r mem => observed r (.tail _ mem)) old (fun key n token hit =>
      known key n token (Log.found.mpr (by
        obtain ⟨nz,x,h,eq⟩ := Log.found.mp hit
        exact ⟨nz,x,.tail _ h,eq⟩)))
    by_cases earlier : published i rs ≠ 0
    · exact prior named earlier
    have fresh := Classical.byContradiction earlier
    have same : i = e.next := by
      apply Classical.byContradiction
      intro diff
      simp [published,diff,fresh] at present
    subst i
    obtain ⟨key,s,token,auth,left,right,_⟩ := observed e (.head _)
    have eq := utf8_injective (Dictionary.unique_token token named)
    subst key
    have nz {x : String} {n} (hit : a.lookup (utf8 x) = some n) (ne : x ≠ "") : n ≠ 0 := by
      rintro rfl
      exact ne (utf8_injective (Dictionary.unique_token hit seed.1))
    obtain ⟨current,_,eligible,_⟩ := Log.accepted step
    have active (later : e.seq ≠ 1) : e.expected ≠ 0 := fun absent =>
      (Log.snapshot eligible).2.1 ((show published e.next rs = e.next from
        Log.branch eligible later absent).symm.trans fresh)
    refine .node (known _ _ named present) auth ?_ ?_
    · intro nonempty
      have valid := nz left nonempty
      have later : e.seq ≠ 1 := fun first => valid (Log.genesis eligible first).2.2.1
      have eq : latest e.name rs = e.first := current.trans (Log.update eligible (active later)).1.symm
      exact prior left (eq ▸ Disk.head_seen (eq.symm ▸ valid))
    · intro nonempty
      have valid := nz right nonempty
      have later : e.seq ≠ 1 := fun first => valid (Log.genesis eligible first).2.2.2.1
      exact prior right (fun zero => valid ((Log.update eligible (active later)).2.trans zero))

theorem rows {a : Dictionary} (seed : a.Seeded) {bs f} (all : a.Covers bs)
    (ground : Grounded f bs) : ∀ e ∈ entries (a.index seed) bs, ObservedRow a f e := by
  induction bs with
  | nil => simp [entries]
  | cons b bs ih =>
    have opt (s : String) (h : ∀ t ∈ (if s.isEmpty then none else some s).toList, a.Named t) :
        a.lookup (utf8 s) = some (token (a.index seed) (if s.isEmpty then none else some s)) := by
      split
      · next empty => rw [empty_expected empty]; exact seed.1
      · next ok => exact (h s (by simp [ok])).assigned.1
    rw [entries,List.forall_mem_cons]
    refine ⟨⟨b.1.next,b.2,?_,ground b (.head _),opt _ ?_,opt _ ?_,rfl,rfl⟩,
      ih (fun s m => all s (by simp [Dictionary.symbols,m])) (fun x mem => ground x (.tail _ mem))⟩
    · exact (all b.1.next (by simp [Dictionary.symbols,bindEvent,Row.attach])).assigned.1
    all_goals intro t h; exact all t (by simp [Dictionary.symbols,bindEvent,Row.attach,h])

theorem complete {f v} (read : Probe.inspect f openView = .ok v) : Complete f v.log := by
  let bs := v.rows.reverse
  let a := Dictionary.initial.extend ((Dictionary.symbols bs).map utf8)
  obtain ⟨seed,_,cover,audited,_⟩ := Dictionary.opened read Dictionary.initial Dictionary.initial_seeded
  have ground : Grounded f bs := fun x h => (Tig.opened read).2.2 x (List.mem_reverse.mp h)
  intro id mem
  obtain ⟨i,named,hit⟩ := locate (rest := []) seed cover (by simpa using mem) rfl
  refine family seed (rows seed cover ground) audited ?_ named hit
  intro key n tokenNZ found
  have positive := (Log.found.mp found).1
  have same : n = (a.index seed).id key := by
    have hit' : a.lookup (utf8 key) = some n := tokenNZ
    cases n with
    | zero => contradiction
    | succ n => exact Option.some.inj (hit'.symm.trans (Dictionary.Named.assigned
        (a := a) (s := key) ⟨n,hit'⟩).1)
  rw [same,published_exact] at found
  split at found
  · assumption
  · contradiction

end Tig.Continuity
