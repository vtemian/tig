import Usage

namespace Tig

private theorem pool (todo acc : List String) (distinct : acc.Nodup) :
    let out := List.eraseDupsBy.loop (· == ·) todo acc
    out.Nodup ∧ ∀ k, k ∈ out ↔ k ∈ todo ∨ k ∈ acc := by
  induction todo generalizing acc with
  | nil => simpa [List.eraseDupsBy.loop] using (List.reverse_perm acc).symm.nodup distinct
  | cons a xs ih =>
    rw [List.eraseDupsBy.loop]
    split
    · next old =>
      have mem : a ∈ acc := by simpa using old
      obtain ⟨keys,same⟩ := ih acc distinct
      exact ⟨keys,fun k => by rw [same]; simp; grind⟩
    · next fresh =>
      have absent : a ∉ acc := by simp at fresh; exact fun h => fresh a h rfl
      obtain ⟨keys,same⟩ := ih (a::acc) (List.nodup_cons.mpr ⟨absent,distinct⟩)
      exact ⟨keys,fun k => by rw [same]; simp; grind⟩

theorem sorted_keys {α} (key : α → String) {xs : List α} (distinct : (xs.map key).Nodup) :
    (xs.mergeSort (fun a b => key a ≤ key b)).Pairwise (fun a b => key a < key b) := by
  let le := fun (a b : α) => decide (key a ≤ key b)
  have sorted : (xs.mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.sorted_mergeSort (le := le)
      (by simp only [le,decide_eq_true_eq]; exact fun _ _ _ => String.le_trans)
      (by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => String.le_total _ _) xs
  have nodup := ((List.mergeSort_perm xs le).symm.map key).nodup distinct
  have ne : (xs.mergeSort le).Pairwise (fun a b => key a ≠ key b) :=
    List.pairwise_map.mp nodup
  apply (sorted.and ne).imp
  rintro a b ⟨lt,diff⟩
  have ab := of_decide_eq_true lt
  exact Classical.byContradiction fun h => diff (String.le_antisymm ab (String.not_lt.mp h))

theorem unique_exact (xs : List String) :
    (unique xs).Pairwise (· < ·) ∧ ∀ k, k ∈ unique xs ↔ k ∈ xs := by
  obtain ⟨distinct,same⟩ := pool xs [] .nil
  have keys : xs.eraseDups.Nodup := distinct
  refine ⟨sorted_keys id (by simpa using keys : (xs.eraseDups.map id).Nodup),?_⟩
  intro k
  rw [unique,List.mem_mergeSort]
  exact (same k).trans (by simp)

theorem refs_sorted (v : View) : v.refs.Pairwise (fun a b => a.1 < b.1) := by
  apply List.Pairwise.filterMap _ _ (unique_exact _).1
  intro a b lt x hx y hy
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact lt

theorem strict_keys {items : Entries} (sorted : items.Pairwise (fun a b => a.1 < b.1)) :
    (items.map Prod.fst).Nodup :=
  List.pairwise_map.mpr (sorted.imp (fun h => String.ne_of_lt h))

private theorem ref_name {name tip j} (h : head name j = some tip) : name ∈ j.map Event.name := by
  induction j with
  | nil => contradiction
  | cons e past ih =>
    rw [head] at h
    split at h
    · next hit => exact List.mem_cons.mpr (.inl (eq_of_beq hit).symm)
    · exact List.mem_cons_of_mem _ (ih h)

theorem refs_latest (v : View) (name : String) : v.refs.lookup name = head name v.log := by
  cases h : head name v.log with
  | some tip =>
    apply member_lookup (strict_keys (refs_sorted v))
    exact List.mem_filterMap.mpr ⟨name,(unique_exact _).2 name |>.mpr (ref_name h),by simp [h]⟩
  | none =>
    cases found : v.refs.lookup name with
    | none => rfl
    | some tip =>
      obtain ⟨k,_,eq⟩ := List.mem_filterMap.mp (lookup_member found)
      obtain ⟨id,hit,pair⟩ := Option.map_eq_some_iff.mp eq
      cases pair
      rw [h] at hit
      contradiction

theorem recover_latest {f v} (names : Probe.Names f)
    (opened : Probe.inspect f openView = .ok v) (closed : ClosedLog f v.log) :
    Reports f .recover (.ok (jsonObject v.refs)) ∧ v.refs.Pairwise (fun a b => a.1 < b.1) ∧
      (v.refs.map Prod.fst).Nodup ∧ ∀ name, v.refs.lookup name = head name v.log :=
  ⟨reports_recover names opened closed,refs_sorted v,strict_keys (refs_sorted v),refs_latest v⟩

end Tig
