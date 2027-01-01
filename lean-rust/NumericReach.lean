import Disk
import Parents

namespace Tig.Numbered.Ancestry

def Edge (target : Log.Target) (p : Nat) :=
  p ≠ 0 ∧ (p = target.2.1 ∨ p = target.2.2.1)

inductive Path (db : Nat → Log.Target) (x : Nat) : Nat → Prop where
  | self : x ≠ 0 → Path db x x
  | parent {q p} : Path db x q → Edge (db q) p → Path db x p

variable {db : Nat → Log.Target} {rs : List Entry} {e : Entry} {i p x y z : Nat}

theorem Path.nonzero (h : Path db x y) : y ≠ 0 := by
  cases h with
  | self nz => exact nz
  | parent _ edge => exact edge.1

theorem Path.trans (h : Path db x y) (rest : Path db y z) : Path db x z := by
  induction rest with
  | self => exact h
  | parent _ link ih => exact .parent ih link

theorem positive (ok : audit rs = true) (mem : e ∈ rs) : e.next ≠ 0 := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨step,old⟩ := Log.split_row ok
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact (Log.snapshot (Log.accepted step).2.2.1).2.1
    · exact ih old earlier

theorem retain (e) (old : published i rs ≠ 0) : published i (e::rs) ≠ 0 := by
  obtain ⟨nz,r,h,eq⟩ := Log.found.mp old
  exact Log.found.mpr ⟨nz,r,.tail _ h,eq⟩

-- Consult the earliest occurrence for an alias. At a first publication
-- the audit either admits an empty genesis or checks both parents.
theorem prior_target (bound : Log.Bound db rs) (ok : audit rs = true)
    (seen : published i rs ≠ 0) (edge : Edge (db i) p) : published p rs.tail ≠ 0 := by
  induction rs with
  | nil => contradiction
  | cons e rs ih =>
    change published p rs ≠ 0
    obtain ⟨step,old⟩ := Log.split_row ok
    by_cases prior : published i rs ≠ 0
    · have h := ih (fun r h => bound r (.tail _ h)) old prior
      cases rs with
      | nil => contradiction
      | cons _ _ => exact retain _ h
    obtain ⟨nz,r,h,eq⟩ := Log.found.mp seen
    rcases List.mem_cons.mp h with rfl | mem
    · subst i
      rw [bound _ (.head _)] at edge
      obtain ⟨current,_,eligible,_⟩ := Log.accepted step
      by_cases first : r.seq = 1
      · obtain ⟨_,_,a,b,_⟩ := Log.genesis eligible first
        simp [Edge,Log.target,a,b] at edge
      have existsRef : r.expected ≠ 0 := by
        intro absent
        have hit : published r.next rs = r.next := Log.branch eligible first absent
        exact prior (hit.symm ▸ nz)
      obtain ⟨fst,snd⟩ := Log.update eligible existsRef
      rcases edge with ⟨ne,left | right⟩
      · have same : latest r.name rs = p := current.trans (fst.symm.trans left.symm)
        rw [← same] at ne ⊢
        exact Disk.head_seen ne
      · have same : r.second = published r.second rs := snd
        change p = r.second at right
        subst p
        rwa [← same]
    · exact False.elim (prior (Log.found.mpr ⟨nz,r,mem,eq⟩))

theorem older (bound : Log.Bound db rs) (ok : audit rs = true)
    (seen : published i rs ≠ 0) (edge : Edge (db i) p) : published p rs ≠ 0 := by
  cases rs with
  | nil => contradiction
  | cons _ _ => exact retain _ (prior_target bound ok seen edge)

theorem earlier (bound : Log.Bound db (e::rs)) (ok : audit (e::rs) = true)
    (link : Edge (Log.target e) p) : published p rs ≠ 0 := by
  have seen : published e.next (e::rs) ≠ 0 := Log.found.mpr ⟨positive ok (.head _),e,.head _,rfl⟩
  rw [← bound _ (.head _)] at link
  exact prior_target bound ok seen link

def advance (ids : List Nat) (r : Entry) :=
  if r.next ∈ ids then ids ++ [r.first,r.second] else ids

def reach (ids : List Nat) (rows : List Entry) := rows.foldl advance ids

theorem added {ids : List Nat} (nz : i ≠ 0) :
    i ∈ advance ids e ↔ i ∈ ids ∨ e.next ∈ ids ∧ Edge (Log.target e) i := by
  by_cases hit : e.next ∈ ids <;> simp [advance,hit,Edge,nz,Log.target]

theorem sound (bound : Log.Bound db rs) (ok : audit rs = true) (ids : List Nat)
    (start : ∀ i ∈ ids, i ≠ 0 → Path db x i) :
    ∀ i ∈ reach ids rs, i ≠ 0 → Path db x i := by
  induction rs generalizing ids with
  | nil => exact start
  | cons e rs ih =>
    apply ih (fun r h => bound r (.tail _ h)) (Log.split_row ok).2 (advance ids e)
    intro q h nz
    rcases (added nz).mp h with old | ⟨hit,edge⟩
    · exact start _ old nz
    · rw [← bound _ (.head _)] at edge
      exact .parent (start _ hit (positive ok (.head _))) edge

theorem reached (bound : Log.Bound db rs) (ok : audit rs = true)
    (nz : i ≠ 0) (hit : i ∈ reach [x] rs) : Path db x i :=
  sound bound ok [x] (by simp; exact Path.self) i hit nz

theorem scan (bound : Log.Bound db rs) (ok : audit rs = true) (ids : List Nat) :
    let result := reach ids rs
    ids ⊆ result ∧ (∀ q ∈ result, q ≠ 0 → q ∈ ids ∨ published q rs ≠ 0) ∧
    ∀ r ∈ rs, r.next ∈ result → ∀ q, Edge (db r.next) q → q ∈ result := by
  induction rs generalizing ids with
  | nil => exact ⟨.refl _,fun _ h _ => .inl h,by simp⟩
  | cons e rs ih =>
    obtain ⟨keep,source,done⟩ := ih (fun r h => bound r (.tail _ h)) (Log.split_row ok).2 (advance ids e)
    have preserve : ids ⊆ advance ids e := by
      intro q h
      unfold advance
      split <;> simp [h]
    refine ⟨preserve.trans keep,?_,?_⟩
    · intro q h nz
      rcases source q h nz with orig | past
      · rcases (added nz).mp orig with old | ⟨_,edge⟩
        · exact .inl old
        · exact .inr (retain e (earlier bound ok edge))
      · exact .inr (retain e past)
    · intro r h reached q edge
      rcases List.mem_cons.mp h with rfl | past
      · rcases source r.next reached (positive ok (.head _)) with start | prior
        · have hit : r.next ∈ ids := by
            apply Classical.byContradiction
            intro absent
            simp [advance,absent] at start
          rw [bound _ (.head _)] at edge
          exact keep ((added edge.1).mpr (.inr ⟨hit,edge⟩))
        · obtain ⟨_,a,mem,eq⟩ := Log.found.mp prior
          rw [← eq] at reached edge
          exact done a mem reached q edge
      · exact done r past reached q edge

theorem exposed (bound : Log.Bound db rs) (ok : audit rs = true)
    (seen : published x rs ≠ 0) (path : Path db x i) :
    published i rs ≠ 0 ∧ i ∈ reach [x] rs := by
  obtain ⟨keep,_,closed⟩ := scan bound ok [x]
  induction path with
  | self => exact ⟨seen,keep (.head _)⟩
  | parent _ edge ih =>
    refine ⟨older bound ok ih.1 edge,?_⟩
    obtain ⟨_,r,h,eq⟩ := Log.found.mp ih.1
    rw [← eq] at ih edge
    exact closed r h ih.2 _ edge

-- The executable walk prepends only real parents. The numeric loop
-- appends both fields, including zero. Membership agrees at every ID.
theorem parents_exact (a : Index) (e : Event) (s : String) :
    (a.id s = token a e.first ∨ a.id s = token a e.second) ↔ s ∈ parents e := by
  have one (o : Option String) : a.id s = token a o ↔ s ∈ o.toList := by
    cases o with
    | none => simp [token,a.positive]
    | some k =>
      simp only [token,Option.toList_some,List.mem_singleton]
      exact ⟨fun h => a.unique h,congrArg _⟩
  rw [one,one,parents,List.mem_append]

theorem same_walk (a : Index) (bs : List BoundRow) (ns : List Nat) (ss : List String)
    (same : ∀ s, a.id s ∈ ns ↔ s ∈ ss) (q : String) :
    a.id q ∈ reach ns (entries a bs) ↔ q ∈ (history bs).foldl follow ss := by
  induction bs generalizing ns ss with
  | nil => exact same q
  | cons b bs ih =>
    rw [entries,show history (b::bs) = bindEvent b :: history bs from rfl, List.foldl_cons]
    apply ih
    intro s
    rw [added (a.positive s)]
    simp only [number,Edge,Log.target,same,parents_exact]
    unfold follow
    have nz := a.positive s
    split
    · rw [List.mem_append]; grind
    · grind

theorem actual (a : Index) (v : View) (tip q : String) :
    a.id q ∈ reach [a.id tip] (entries a v.rows.reverse) ↔ q ∈ walk v.log tip := by
  apply same_walk
  intro s
  rw [List.mem_singleton,List.mem_singleton]
  exact ⟨fun h => a.unique h,congrArg _⟩

end Tig.Numbered.Ancestry
