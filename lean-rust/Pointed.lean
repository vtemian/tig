import ObjectWalk

namespace Tig.Probe

-- Stop immediately before a known request, as opposed to an arbitrary
-- prefix that could also be the entire completed trace.
def Pointed {α} (dir : UInt32) (p : Probe α) (t : Trace) (q : Request) :=
  ∃ r, Script.Partial (p.run dir) (t ++ [(q,r)])

namespace Pointed
variable {α β} {dir : UInt32} {p : Probe α} {t : Trace} {q : Request}

theorem actual {w k v} (h : Script.At (p.run dir) w t (.ask q k) v) : Pointed dir p t q :=
  ⟨⟨1,0,ByteArray.empty⟩,h.extend (.next (.stop _))⟩

theorem active (h : Pointed dir p t q) (safe : Objects p) : Active dir t q := by
  obtain ⟨_,cut⟩ := h
  exact safe.pointed cut

private theorem quiet {a : Result α}
    (cut : Script.Partial (.done a) (t ++ [(q,r)])) : False := by
  generalize eq : t ++ [(q,r)] = calls at cut
  cases cut
  simp at eq

theorem failed {e} (h : Pointed dir (Probe.fail (α := α) e) t q) : False := by
  obtain ⟨_,cut⟩ := h
  exact quiet (a := .error e) cut

theorem pure_result {r : Result α} (h : Pointed dir (Probe.lift r) t q) : False := by
  obtain ⟨_,cut⟩ := h
  cases r <;> exact quiet cut

theorem split {k : α → Probe β} (h : Pointed dir (p >>= k) t q) :
    Pointed dir p t q ∨ ∃ a left right, t = left ++ right ∧
      Script.Runs (p.run dir) left (.ok a) ∧ Pointed dir (k a) right q := by
  obtain ⟨r,cut⟩ := h
  rw [distribute] at cut
  rcases cut.bind_cases _ _ with past | ⟨v,left,right,eq,finished,pending⟩
  · exact .inl ⟨r,past⟩
  suffices (t ++ [(q,r)]) <+: left ∨ ∃ mid, t = left ++ mid ∧ right = mid ++ [(q,r)] by
    rcases this with earlier | ⟨mid,rfl,rfl⟩
    · exact .inl ⟨r,finished.front earlier⟩
    cases v with
    | error e => exact False.elim (quiet (a := .error e) pending)
    | ok a => exact .inr ⟨a,left,mid,rfl,finished,r,pending⟩
  rcases List.append_eq_append_iff.mp eq.symm with ⟨mid,x,y⟩ | ⟨mid,x,y⟩
  · exact .inr ⟨mid,x,y⟩
  · cases mid with
    | nil => exact .inr ⟨[],by simpa using x.symm,by simpa using y.symm⟩
    | cons h mid =>
      obtain ⟨rfl,empty⟩ := List.cons.inj y
      simp at empty
      exact .inl (by simp [x,empty.1])

theorem during_bind {k : α → Probe β} (h : Pointed dir (p >>= k) t q) (safe : Objects p)
    (tail : ∀ a left right, t = left ++ right → Script.Runs (p.run dir) left (.ok a) →
      Pointed dir (k a) right q → Active dir right q) : Active dir t q := by
  rcases h.split with first | ⟨a,left,right,rfl,done,now⟩
  · exact first.active safe
  · exact Active.prepend (safe done) (tail a left right rfl done now)

-- A single probe cannot be active on a hit in the pending batch.
theorem loading {b key} {parse : Bytes → Result α}
    (h : Pointed dir (loadObject b key >>= fun xs => lift (parse xs : Result α)) t q) :
    hexWord 64 key = true ∧ b.lookup key = none ∧ Loading dir key t q := by
  obtain ⟨r,cut⟩ := h
  obtain ⟨rest,_,full⟩ := cut.extension
  obtain ⟨_,probe,_⟩ := decoded (parse := parse) full
  rw [List.append_assoc,List.singleton_append] at probe
  generalize eq : t ++ (q,r)::rest = calls at probe
  cases probe with
  | invalid | cached => simp at eq
  | missing _ valid miss _ | denied _ valid miss _ _ =>
    cases t with
    | nil => cases eq; exact ⟨valid,miss,.file⟩
    | cons => simp at eq
  | opened _ _ _ valid miss good =>
    refine ⟨valid,miss,?_⟩
    cases t with
    | nil => cases eq; exact .file
    | cons a t =>
      obtain ⟨rfl,first⟩ := List.cons.inj eq
      cases t with
      | nil => cases first; exact .read good
      | cons a t =>
        obtain ⟨rfl,second⟩ := List.cons.inj first
        cases t with
        | nil => cases second; exact .close good
        | cons => simp at second

theorem search {tree path} (h : Pointed dir (Lookup.search tree path) t q) :
    ∃ key, tree.lookup (slot path) = some key ∧
      ((hexWord 64 key = true ∧ Loading dir key t q) ∨
      ∃ group items blob last, t = group ++ last ∧
        Decoded dir [] key (buckets (slot path)) group (.ok items) ∧
        items.lookup path = some blob ∧ hexWord 64 blob = true ∧ Loading dir blob last q) := by
  unfold Lookup.search at h
  split at h
  · next key hit =>
    refine ⟨key,hit,?_⟩
    rcases h.split with first | ⟨items,group,last,rfl,read,tail⟩
    · obtain ⟨valid,_,load⟩ := loading (parse := buckets (slot path)) first
      exact .inl ⟨valid,load⟩
    split at tail
    · next id present =>
      obtain ⟨valid,_,load⟩ := loading (parse := strip "blob") tail
      exact .inr ⟨group,items,id,last,rfl,decoded read,present,valid,load⟩
    · exact False.elim tail.failed
  · exact False.elim h.failed

theorem cat {v : View} {id path}
    (h : Pointed dir (v.cat id path) t q) :
    seen v.log id = true ∧
      ((hexWord 64 id = true ∧ Loading dir id t q) ∨ ∃ s loaded now,
        t = loaded ++ now ∧ Decoded dir [] id readSnapshot loaded (.ok s) ∧
        Pointed dir (Lookup.search s.tree path) now q) := by
  change Pointed dir (v.root id >>= fun s => Lookup.search s.tree path) t q at h
  rcases h.split with first | ⟨s,loaded,now,rfl,root,tail⟩
  · unfold View.root at first
    split at first
    · next visible =>
      obtain ⟨valid,_,read⟩ := loading (parse := readSnapshot) first
      exact ⟨visible,.inl ⟨valid,read⟩⟩
    · exact False.elim first.failed
  · cases Lookup.root root with
    | read visible got => exact ⟨visible,.inr ⟨s,loaded,now,rfl,got,tail⟩⟩

end Pointed
end Tig.Probe
