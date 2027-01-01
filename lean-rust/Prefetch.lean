import Decoded

namespace Tig.Probe

-- Prefix already processed, including steps that perform no requests.
-- Each fetched value is added to the cache at its first occurrence.
inductive Prefetched (dir : UInt32) (batch : Batch) (tree : Entries) :
    Batch → Changes → Trace → Batch → Prop where
  | nil (cache) : Prefetched dir batch tree cache [] [] cache
  | absent {cache path value xs t last} :
      tree.lookup (slot path) = none →
      Prefetched dir batch tree cache xs t last →
      Prefetched dir batch tree cache ((path,value)::xs) t last
  | hit {cache path value id raw xs t last} :
      tree.lookup (slot path) = some id → cache.lookup id = some raw →
      Prefetched dir batch tree cache xs t last →
      Prefetched dir batch tree cache ((path,value)::xs) t last
  | read {cache path value id raw xs left right last} :
      tree.lookup (slot path) = some id → cache.lookup id = none →
      Fetched dir batch id left (.ok raw) →
      Prefetched dir batch tree ((id,raw)::cache) xs right last →
      Prefetched dir batch tree cache ((path,value)::xs) (left ++ right) last

def FailedInput (dir : UInt32) (batch : Batch) (tree : Entries)
    (start : Batch) (xs : Changes) (t : Trace) (e : String) :=
  ∃ path value id earlier rest cache calls last,
    xs = earlier ++ (path,value)::rest ∧ t = calls ++ last ∧
    Prefetched dir batch tree start earlier calls cache ∧
    tree.lookup (slot path) = some id ∧ cache.lookup id = none ∧
    Fetched dir batch id last (.error e)

attribute [local instance] probeLaws

theorem Prefetched.cons {dir batch tree start next path value left xs right last}
    (step : Script.Runs ((prefetch tree batch start (path,value)).run dir) left (.ok next))
    (prior : Prefetched dir batch tree next xs right last) :
    Prefetched dir batch tree start ((path,value)::xs) (left ++ right) last := by
  unfold prefetch at step
  cases slotID : tree.lookup (slot path) with
  | none =>
    simp only [slotID] at step
    cases step
    exact .absent slotID prior
  | some id =>
    cases seen : start.lookup id with
    | some raw =>
      simp only [slotID,seen] at step
      cases step
      exact .hit slotID seen prior
    | none =>
      simp only [slotID,seen,Option.isSome_none,Bool.false_eq_true,if_false,pure_bind] at step
      obtain ⟨_,_,_,rfl,got,done⟩ := split_run step
      cases done
      rw [List.append_nil]
      exact .read slotID seen (fetched got) prior

theorem collected {dir batch tree start t last} {xs : Changes}
    (h : Script.Runs ((xs.foldlM (prefetch tree batch) start).run dir) t (.ok last)) :
    Prefetched dir batch tree start xs t last := by
  induction xs generalizing start t with
  | nil => cases h; exact .nil _
  | cons pair more ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_,_,_,rfl,step,tail⟩ := split_run h
    exact Prefetched.cons step (ih tail)

theorem failed_input {dir batch tree start t e} {xs : Changes}
    (h : Script.Runs ((xs.foldlM (prefetch tree batch) start).run dir) t (.error e)) :
    FailedInput dir batch tree start xs t e := by
  induction xs generalizing start t with
  | nil => cases h
  | cons pair more ih =>
    rcases pair with ⟨path,value⟩
    rw [List.foldlM_cons] at h
    rcases split_any h with ⟨_,eq,step⟩ | ⟨next,left,right,rfl,step,tail⟩
    · cases eq
      unfold prefetch at step
      split at step
      · next id present =>
        cases seen : start.lookup id with
        | some => rw [seen] at step; cases step
        | none =>
          simp only [seen,Option.isSome_none,Bool.false_eq_true,if_false,pure_bind] at step
          rcases split_any step with ⟨_,same,bad⟩ | ⟨_,_,_,_,_,done⟩
          · cases same
            exact ⟨path,value,id,[],more,start,[],_,rfl,rfl,.nil _,present,seen,fetched bad⟩
          · cases done
      · cases step
    · obtain ⟨p,v,id,before,rest,cache,calls,last,rfl,rfl,prior,slotID,miss,bad⟩ := ih tail
      exact ⟨p,v,id,(path,value)::before,rest,cache,left ++ calls,last,rfl,
        (List.append_assoc ..).symm,Prefetched.cons step prior,slotID,miss,bad⟩

def wanted (tree : Entries) (xs : Changes) := xs.filterMap fun x => tree.lookup (slot x.1)

theorem Prefetched.keys {dir batch tree start xs t last}
    (h : Prefetched dir batch tree start xs t last) (key : String) :
    key ∈ last.map Prod.fst ↔ key ∈ start.map Prod.fst ∨ key ∈ wanted tree xs := by
  induction h with
  | nil => simp [wanted]
  | absent gone _ ih => simpa [wanted,gone] using ih
  | @hit cache path value id raw xs t last present seen _ ih =>
    have inside : id ∈ cache.map Prod.fst := List.mem_map_of_mem (lookup_member seen)
    rw [ih]
    simp only [wanted,List.filterMap_cons,present,List.mem_cons]
    grind
  | read present _ _ _ ih =>
    rw [ih]
    simp only [wanted,List.filterMap_cons,present,List.map_cons,List.mem_cons]
    grind

theorem Prefetched.distinct {dir batch tree start xs t last}
    (h : Prefetched dir batch tree start xs t last) (keys : (start.map Prod.fst).Nodup) :
    (last.map Prod.fst).Nodup := by
  induction h with
  | nil => exact keys
  | absent _ _ ih | hit _ _ _ ih => exact ih keys
  | read _ miss _ _ ih =>
    apply ih
    refine List.nodup_cons.mpr ⟨?_,keys⟩
    intro mem
    obtain ⟨pair,inside,same⟩ := List.mem_map.mp mem
    exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp miss pair inside) same.symm

-- Resolve the input prefix of the actual edit, regardless of what the
-- later stages return. Slot access comes before rebuild diagnostics.
def EditInputs (dir : UInt32) (v : View) (id : String) (batch : Batch) (changes : Changes)
    (t : Trace) (out : Result Proposal) :=
  (seen v.log id = false ∧ t = [] ∧ out = .error "unpublished snapshot") ∨
  (seen v.log id = true ∧
   ((∃ e, out = .error e ∧ Decoded dir [] id readSnapshot t (.error e)) ∨
    ∃ root loaded rest, t = loaded ++ rest ∧ Decoded dir [] id readSnapshot loaded (.ok root) ∧
      ((∃ e, out = .error e ∧ FailedInput dir batch root.tree [] changes rest e) ∨
       ∃ cache fetched tail, rest = fetched ++ tail ∧ Prefetched dir batch root.tree [] changes fetched cache ∧
         (cache.map Prod.fst).Nodup ∧ (∀ k, k ∈ cache.map Prod.fst ↔ k ∈ wanted root.tree changes) ∧
         ((∃ e, rebuild root.tree cache changes = .error e ∧ tail = [] ∧ out = .error e) ∨
          ∃ dirty, rebuild root.tree cache changes = .ok dirty ∧ Aligned dirty))))

theorem inputs {dir v name id other guard batch changes t out}
    (h : Script.Runs ((View.edit v name id other guard batch changes).run dir) t out) :
    EditInputs dir v id batch changes t out := by
  unfold View.edit View.root at h
  split at h
  · next published =>
    refine .inr ⟨published,?_⟩
    rcases split_any h with ⟨e,eq,bad⟩ | ⟨root,loaded,rest,rfl,good,h⟩
    · exact .inl ⟨e,eq,decoded bad⟩
    refine .inr ⟨root,loaded,rest,rfl,decoded good,?_⟩
    rcases split_any h with ⟨e,eq,bad⟩ | ⟨cache,calls,tail,rfl,ok,h⟩
    · exact .inl ⟨e,eq,failed_input bad⟩
    have read := collected ok
    refine .inr ⟨cache,calls,tail,rfl,read,read.distinct .nil,fun k => by simpa using read.keys k,?_⟩
    cases built : rebuild root.tree cache changes with
    | ok dirty => exact .inr ⟨dirty,rfl,rebuilt_slots built⟩
    | error e =>
      rw [built] at h
      cases h
      exact .inl ⟨e,rfl,rfl,rfl⟩
  · next missing =>
    cases h
    exact .inl ⟨Bool.eq_false_iff.mpr missing,rfl,rfl⟩

end Tig.Probe
