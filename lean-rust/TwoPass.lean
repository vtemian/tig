import MergeImages

namespace Tig.TwoPass
open PathEffects

variable {b x y paths : Entries} {start out : Changes}

def code (b x y : Entries) (k : String) := Choices.choose (b.lookup k) (x.lookup k) (y.lookup k)

-- A saved deletion is present with value none. Omitting the change
-- altogether leaves the old map entry untouched.
def save (prior : Changes) (k : String) (v : Option String) (c : Nat) :=
  if c = 2 then alter prior k (some v) else prior

theorem saved (sorted : Sorted start) (k v c) :
    Sorted (save start k v c) ∧ ∀ q, (save start k v c).lookup q =
      if q = k ∧ c = 2 then some v else start.lookup q := by
  unfold save
  split
  · next yes =>
    refine ⟨sorted_alter sorted _ _,?_⟩
    intro q
    rw [alter,normalize (distinct (keys sorted) _ _)]
    have rest : (start.filter (fun x => x.1 != k)).lookup q =
        if q = k then none else start.lookup q := by
      clear sorted
      induction start with
      | nil => simp
      | cons p tail ih =>
        obtain ⟨key,value⟩ := p
        by_cases hit : key = k <;> by_cases same : q = key <;>
          simp [List.lookup,hit,same,ih] <;> grind
    simp [change,List.lookup,rest,yes]
    grind
  · next no => simp [no,sorted]

def collect (b x y : Entries) (prior : Changes) : Entries → Option Changes
  | [] => some prior
  | (key,_)::rest =>
    let c := code b x y key
    if c = 0 then none else collect b x y (save prior key (y.lookup key) c) rest

def queried (b x y : Entries) (prior : Changes) (paths : Entries) (q : String) :=
  if q ∈ paths.map Prod.fst then
    if code b x y q = 0 then none
    else some (if code b x y q = 2 then some (y.lookup q) else prior.lookup q)
  else some (prior.lookup q)

theorem step (sorted : Sorted start) (key value) (ok : code b x y key ≠ 0) (q : String) :
    queried b x y (save start key (y.lookup key) (code b x y key)) paths q =
      queried b x y start ((key,value)::paths) q := by
  simp only [queried,(saved sorted _ _ _).2,List.map_cons,List.mem_cons]
  by_cases same : q = key
  · subst q; simp [ok]; grind
  · simp [same]; grind

theorem collected (sorted : Sorted start) (ok : collect b x y start paths = some out) :
    Sorted out ∧ ∀ q, some (out.lookup q) = queried b x y start paths q := by
  induction paths generalizing start with
  | nil => cases ok; exact ⟨sorted,by simp [queried]⟩
  | cons p paths ih =>
    obtain ⟨k,v⟩ := p
    simp only [collect] at ok
    split at ok
    · contradiction
    · next valid =>
      obtain ⟨order,answer⟩ := ih (saved sorted _ _ _).1 ok
      exact ⟨order,fun q => (answer q).trans (step sorted k v valid q)⟩

theorem stopped (bad : collect b x y start paths = none) : Choices.ConflictAt b x y := by
  induction paths generalizing start with
  | nil => contradiction
  | cons p paths ih =>
    obtain ⟨k,v⟩ := p
    simp only [collect] at bad
    split at bad
    · next hit => exact ⟨k,hit⟩
    · exact ih bad

def passes (b x y : Entries) :=
  (collect b x y [] b).bind fun first => collect b x y first y

theorem missing {q : String} {xs : Entries} (no : q ∉ xs.map Prod.fst) : xs.lookup q = none :=
  List.lookup_eq_none_iff.mpr fun p h => bne_iff_ne.mpr fun eq =>
    no (List.mem_map.mpr ⟨p,h,eq.symm⟩)

theorem resolved (ok : passes b x y = some out) : Sorted out ∧ Choices.Resolved b x y out := by
  unfold passes at ok
  cases h : collect b x y [] b with
  | none => rw [h] at ok; contradiction
  | some first =>
    rw [h] at ok
    obtain ⟨order,one⟩ := collected .nil h
    obtain ⟨sorted,two⟩ := collected order ok
    refine ⟨sorted,?_⟩
    intro q
    have old := one q
    rw [two]
    by_cases keep : code b x y q = 2
    · have choice : Choices.choose (b.lookup q) (x.lookup q) (y.lookup q) = 2 := keep
      by_cases right : q ∈ y.map Prod.fst
      · simp [queried,right,keep,Choices.selected,choice]
      by_cases left : q ∈ b.map Prod.fst
      · simpa [queried,right,left,keep,Choices.selected,choice] using old
      rw [missing right,missing left,Choices.keep] at choice
      contradiction
    · have prior : first.lookup q = none := by
        unfold queried at old
        split at old
        · split at old
          · contradiction
          · simpa [keep] using old
        · exact Option.some.inj old
      have valid : code b x y q ≠ 0 := by
        intro bad
        have noY : q ∉ y.map Prod.fst := by
          intro h
          have impossible := two q
          simp [queried,h,bad] at impossible
        have noB : q ∉ b.map Prod.fst := by intro h; simp [queried,h,bad] at old
        simp [code,missing noY,missing noB,Choices.keep] at bad
      simp only [queried,keep,valid,prior,if_false,ite_self]
      unfold code at keep valid
      unfold Choices.selected
      split <;> first | contradiction | rfl

theorem same_order {l r : Changes} (left : Sorted l) (right : Sorted r)
    (same : ∀ p, p ∈ l ↔ p ∈ r) : l = r := by
  induction l generalizing r with
  | nil => cases r with
    | nil => rfl
    | cons p _ => have h := (same p).mpr (.head _); contradiction
  | cons a xs ih =>
    cases r with
    | nil => have h := (same a).mp (.head _); contradiction
    | cons b ys =>
      obtain ⟨before,ls⟩ := List.pairwise_cons.mp left
      obtain ⟨earlier,rs⟩ := List.pairwise_cons.mp right
      have eq : a = b := by
        rcases List.mem_cons.mp ((same a).mp (.head _)) with hit | ha
        · exact hit
        rcases List.mem_cons.mp ((same b).mpr (.head _)) with hit | hb
        · exact hit.symm
        exact False.elim (String.lt_irrefl _ (String.lt_trans (before b hb) (earlier a ha)))
      subst b
      congr 1
      apply ih ls rs
      intro p
      by_cases eq : p = a
      · subst p
        exact iff_of_false (fun h => String.lt_irrefl _ (before a h))
          (fun h => String.lt_irrefl _ (earlier a h))
      · simpa [eq] using same p

theorem executable (b x y : Entries) : passes b x y = (plan b x y).toOption := by
  cases h : passes b x y with
  | none =>
    have bad : Choices.ConflictAt b x y := by
      unfold passes at h
      cases one : collect b x y [] b with
      | none => exact stopped one
      | some mid => rw [one] at h; exact stopped (start := mid) (paths := y) h
    rw [(Choices.plan_conflict ..).mpr bad]
    rfl
  | some result =>
    obtain ⟨order,answers⟩ := resolved h
    cases decision : plan b x y with
    | error e =>
      have same : e = "conflict" := by simp only [plan] at decision; split at decision <;> cases decision; rfl
      subst e
      exact False.elim (Choices.impossible answers ((Choices.plan_conflict ..).mp decision))
    | ok changes =>
      have sorted := MergeImages.planned decision
      have look (q) := Option.some.inj ((answers q).trans ((Choices.resolved decision) q).symm)
      apply congrArg some
      apply same_order order sorted
      rintro ⟨q,v⟩
      exact ⟨fun mem => lookup_member ((look q).symm.trans (member_lookup (keys order) mem)),
        fun mem => lookup_member ((look q).trans (member_lookup (keys sorted) mem))⟩

end Tig.TwoPass
