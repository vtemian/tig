import NumericBase
import WireOpening

namespace Tig.Numbered.Ancestry

def Related (a : Index) (e : Event) (r : Entry) :=
  r.next = a.id e.next ∧ ∀ s, Edge (Log.target r) (a.id s) ↔ s ∈ parents e

theorem related (a : Index) (bs : List BoundRow) :
    (∀ e ∈ history bs, ∃ r ∈ entries a bs, Related a e r) ∧
    (∀ r ∈ entries a bs, ∃ e ∈ history bs, Related a e r) := by
  induction bs with
  | nil => simp [history,entries]
  | cons b bs ih =>
    rw [entries,show history (b::bs) = bindEvent b :: history bs from rfl]
    have first (past width stamp) : Related a (bindEvent b) (number a past (bindEvent b) width stamp) :=
      ⟨rfl,fun s => (and_iff_right (a.positive s)).trans (parents_exact a _ s)⟩
    constructor
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨_,.head _,first _ _ _⟩
      obtain ⟨r,h,same⟩ := ih.1 e old
      exact ⟨r,.tail _ h,same⟩
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨_,.head _,first _ _ _⟩
      obtain ⟨e,h,same⟩ := ih.2 r old
      exact ⟨e,.tail _ h,same⟩

abbrev numbered (a : Index) (v : View) := entries a v.rows.reverse

theorem audited (a : Index) (v : View) : audit (numbered a v) = true :=
  (audit_exact a _).trans v.checked

theorem visible (a : Index) (v : View) (s : String) :
    published (a.id s) (numbered a v) ≠ 0 ↔ seen v.log s = true := by
  rw [numbered,published_exact]
  change (if seen v.log s then a.id s else 0) ≠ 0 ↔ _
  split <;> simp_all [a.positive]

theorem named {a v i} (seen : published i (numbered a v) ≠ 0) :
    ∃ s, i = a.id s := by
  obtain ⟨_,r,h,rfl⟩ := Log.found.mp seen
  obtain ⟨e,_,id,_⟩ := (related a v.rows.reverse).2 r h
  exact ⟨_,id⟩

-- The table need only agree with the cache used in the actual replay.
-- No subsequent availability or stability assumption is needed.
variable {a : Index} {v : View} {db : Nat → Log.Target} {x y : String}

theorem complete_walk (bound : Log.Bound db (numbered a v)) (tip : String) :
    closed v.log (walk v.log tip) = true := by
  apply List.all_eq_true.mpr
  intro e h
  by_cases hit : e.next ∈ walk v.log tip
  · simp [hit]
    intro s par
    obtain ⟨r,mem,id,link⟩ := (related a v.rows.reverse).1 e h
    apply (actual a v tip s).mp
    have found := (actual a v tip e.next).mpr hit
    rw [← id] at found
    exact (scan bound (audited a v) [a.id tip]).2.2 r mem found _
      (by rw [bound _ mem]; exact (link s).mpr par)
  · simp [hit]

theorem common_actual (a : Index) (v : View) (x y q : String) :
    both (reach [a.id x] (numbered a v)) (reach [a.id y] (numbered a v)) (a.id q) = true ↔
      q ∈ common v.log x y := by
  simp [both,common,numbered,actual]

theorem frontier_actual (bound : Log.Bound db (numbered a v)) (seenX : seen v.log x = true)
    (y q : String) :
    a.id q ∈ candidates (a.id x) (a.id y) (numbered a v) ↔ q ∈ frontier v.log x y := by
  have ok := audited a v
  have eq := common_actual a v x y
  rw [candidates,List.mem_filter,frontier,List.mem_filter]
  constructor
  · rintro ⟨_,choice⟩
    obtain ⟨hit,free⟩ := Bool.and_eq_true_iff.mp choice
    refine ⟨(eq q).mp hit,?_⟩
    rw [Bool.not_eq_true',Bool.eq_false_iff,Ne,List.contains_iff_mem] at free
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro lowerChild
    obtain ⟨e,h,test⟩ := List.any_eq_true.mp lowerChild
    simp only [Bool.and_eq_true,List.contains_iff_mem] at test
    obtain ⟨r,mem,id,link⟩ := (related a v.rows.reverse).1 e h
    exact free ((below_iff (a.positive q)).mpr
      ⟨r,mem,by rw [id]; exact (eq _).mpr test.1,(link _).mpr test.2⟩)
  · rintro ⟨commonQ,free⟩
    have hit := (eq q).mpr commonQ
    have left := (Bool.and_eq_true_iff.mp hit).1
    have path := reached bound ok (a.positive q) (List.contains_iff_mem.mp left)
    have pub := (exposed bound ok ((visible a v x).mpr seenX) path).1
    refine ⟨List.mem_map.mpr (Log.found.mp pub).2,Bool.and_eq_true_iff.mpr ⟨hit,?_⟩⟩
    rw [Bool.not_eq_true',Bool.eq_false_iff,Ne,List.contains_iff_mem]
    intro bad
    obtain ⟨r,mem,other,link⟩ := (below_iff (a.positive q)).mp bad
    obtain ⟨e,h,id,edge⟩ := (related a v.rows.reverse).2 r mem
    rw [id] at other
    rw [Bool.not_eq_true',Bool.eq_false_iff] at free
    exact free (List.any_eq_true.mpr ⟨e,h,by
      simp only [Bool.and_eq_true,List.contains_iff_mem]
      exact ⟨(eq _).mp other,(edge q).mp link⟩⟩)

theorem succeeds (bound : Log.Bound db (numbered a v)) (x y q : String) :
    base (a.id x) (a.id y) (numbered a v) = a.id q ↔ Tig.base v.log x y = .ok q := by
  have ok := audited a v
  have left := complete_walk bound x
  have right := complete_walk bound y
  constructor
  · intro hit
    obtain ⟨l,r,_⟩ := operands ok (hit.symm ▸ a.positive q)
    have lhs := (visible a v x).mp l
    have rhs := (visible a v y).mp r
    obtain ⟨mem,unique⟩ := (picked ok (a.positive q)).mp hit
    have corr := frontier_actual bound lhs y
    have member := (corr q).mp mem
    have one (k) (h : k ∈ frontier v.log x y) : k = q := a.unique (unique _ ((corr k).mpr h))
    have distinct : (frontier v.log x y).Nodup := (set_keys _).filter _
    have single : frontier v.log x y = [q] := by
      generalize frontier v.log x y = xs at member one distinct ⊢
      cases xs with
      | nil => contradiction
      | cons k ks =>
        have same := one k (.head _)
        subst k
        cases ks with
        | nil => rfl
        | cons i rest =>
          have same := one i (.tail _ (.head _))
          subst i
          exact False.elim ((List.nodup_cons.mp distinct).1 (.head _))
    simp [Tig.base,lhs,rhs,left,right,single]
  · intro success
    unfold Tig.base at success
    split at success
    · next valid =>
      simp only [Bool.and_eq_true] at valid
      have corr := frontier_actual bound valid.1.1.1 y
      split at success
      · next eq =>
        cases success
        refine (picked ok (a.positive q)).mpr ⟨(corr q).mpr (by simp [eq]),?_⟩
        intro i mem
        obtain ⟨s,rfl⟩ := named (rejected_zero ok mem)
        have h := (corr s).mp mem
        rw [eq,List.mem_singleton] at h
        rw [h]
      · contradiction
    · contradiction

theorem same_base (bound : Log.Bound db (numbered a v)) (x y : String) :
    base (a.id x) (a.id y) (numbered a v) = token a (Tig.base v.log x y).toOption := by
  cases h : Tig.base v.log x y with
  | ok q => exact (succeeds bound x y q).mpr h
  | error msg =>
    change _ = 0
    apply Classical.byContradiction
    intro nz
    obtain ⟨q,hit⟩ := named (operands (audited a v) nz).2.2
    have success := (succeeds bound x y q).mp hit
    rw [h] at success
    contradiction

theorem cached {d b table ids t} (cache : WireCache.Cached d b [] (numbered a v) table ids t)
    (x y : String) :
    base (a.id x) (a.id y) (numbered a v) = token a (Tig.base v.log x y).toOption :=
  same_base (WireCache.cache_bound cache (fun i => (table i).getD (0,0,0,0))
    (fun _ _ h => by simp [h])) x y

theorem conflict (bound : Log.Bound db (numbered a v))
    (absent : base (a.id x) (a.id y) (numbered a v) = 0) :
    Tig.base v.log x y = .error "conflict" := by
  cases h : Tig.base v.log x y with
  | ok q => exact False.elim (a.positive q (((succeeds bound x y q).mpr h).symm.trans absent))
  | error msg =>
    unfold Tig.base at h
    split at h
    · split at h <;> cases h
      rfl
    · cases h; rfl

-- Even before tying the numeric tokens to strings, a nonzero result
-- cannot fail the reverse name lookup in a replayed dictionary.
theorem spelled {source d es footer rs stamp ids i j}
    (loaded : WireFrame.Replayed source d es footer rs stamp ids)
    (nz : base i j rs ≠ 0) :
    ∃ bytes, d.names[base i j rs]? = some bytes ∧ WireIndex.Listed bytes es := by
  obtain ⟨_,_,ok⟩ := loaded.checked
  have pub := (operands (Log.checked.mp ok).1 nz).2.2
  have rows := Correspondence.complete loaded.fields
  rw [List.reverse_reverse] at rows
  obtain ⟨bytes,found,listed⟩ := WireIndex.replay_root rows (List.mem_map.mpr (Log.found.mp pub).2)
  exact ⟨_,(d.faithful _ _).mp found,by simpa using listed⟩

end Tig.Numbered.Ancestry
