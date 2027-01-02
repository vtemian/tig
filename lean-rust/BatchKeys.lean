import EditsApplied

namespace Tig.Numbered.BatchKeys
open Grant

-- The lookup table is independent of the dictionary that generated
-- the candidates. Repeated addresses do not require cancellation by ID.
theorem last {prior front} {x : Permit.Candidate} {id} {table : Bytes → Option Nat}
    (eq : keys (prior ++ [x]) = front ++ [table id]) :
    keys prior = front ∧ table id = some x.key := by
  have rev := congrArg List.reverse eq
  simp only [keys,List.map_append,List.map_singleton,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.cons.injEq] at rev
  exact ⟨List.reverse_inj.mp rev.2,rev.1.symm⟩

def ids (ms : List Permit.Layout) := ms.map fun m => utf8 (address m.raw)

def Bound (a : Dictionary) (table : Bytes → Option Nat) (xs : List Trial) :=
  ∀ x ∈ xs, table (utf8 x.key) = some (a.code x.key)

-- Carry the first trial into the prefix and strip it only after
-- accounting for the entire suffix. Equality of raws prevents truncation.
theorem series {dir before xs after ms} (runs : Trial.Series dir before xs after)
    (same : xs.map Trial.raw = List.map Permit.Layout.raw ms)
    (a : Dictionary) (table : Bytes → Option Nat) (prior front)
    (eq : keys (prior ++ List.zipWith (Permit.ofTrial a) xs ms) =
      front ++ (ids ms).map table) :
    keys prior = front ∧ Bound a table xs := by
  induction runs generalizing ms prior front with
  | nil =>
    cases ms with
    | nil => exact ⟨by simpa [ids] using eq,by simp [Bound]⟩
    | cons => contradiction
  | @cons x xs after ran _ ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      obtain ⟨one,rest⟩ := List.cons.inj same
      have addr := (Trial.proposed ran).1.trans (congrArg address one)
      obtain ⟨pre,tail⟩ := ih rest (prior ++ [Permit.ofTrial a x m])
        (front ++ [table (utf8 (address m.raw))]) (by simpa [ids,List.append_assoc] using eq)
      obtain ⟨before,head⟩ := last pre
      exact ⟨before,List.forall_mem_cons.mpr ⟨by simpa only [Permit.ofTrial,← addr] using head,tail⟩⟩

theorem files {before edits dir t changes after}
    (run : Script.Runs ((stagePatch before edits).run dir) t (.ok (changes,after))) :
    ∃ xs, Trial.Series dir before xs after ∧ t = xs.flatMap Trial.calls ∧
      xs.map Trial.raw = Trial.blobs edits ∧
      ∀ a table prior front, keys (prior ++ List.zipWith (Permit.ofTrial a) xs
        ((Trial.blobs edits).map blob)) = front ++ ((Trial.blobs edits).map
          (fun raw => utf8 (address raw))).map table → keys prior = front ∧ Bound a table xs := by
  obtain ⟨_,xs,runs,same,trace⟩ := Trial.staged run
  refine ⟨xs,runs,trace,same,fun a table prior front eq => ?_⟩
  apply series runs (ms := (Trial.blobs edits).map blob) _ a table prior front
  · simpa [ids,Function.comp_def,blob] using eq
  · simpa [Function.comp_def,blob] using same

theorem slots {dir tree b dirty t final after}
    (saved : Probe.Saved dir tree b dirty t final after) :
    ∃ xs, Trial.Series dir b xs after ∧ (xs.flatMap Trial.calls).Sublist t ∧
      xs.map Trial.raw = (Permit.slots dirty).map Permit.Layout.raw ∧
      ∀ a table prior front, keys (prior ++ List.zipWith (Permit.ofTrial a) xs (Permit.slots dirty))
        = front ++ (ids (Permit.slots dirty)).map table → keys prior = front ∧ Bound a table xs := by
  suffices Trial.Inside dir b t after ((Permit.slots dirty).map Permit.Layout.raw) by
    obtain ⟨xs,runs,same,trace⟩ := this
    exact ⟨xs,runs,trace,same,series runs same⟩
  induction saved with
  | nil => exact ⟨[],.nil _,rfl,by simp⟩
  | erase _ ih => exact ih
  | @put tree b tag items rest checks calls tail key next final last ne checked ran more ih =>
    have step := (Trial.single ran).2.join ih
    have result : Trial.Inside dir b (checks ++ (calls ++ tail)) last
        ([bucket items] ++ (Permit.slots rest).map Permit.Layout.raw) := by
      simpa using step.grow checks []
    simpa [Permit.slots,ne] using result

-- Retain the successful bucket calls and the actual final reservation.
-- The front accounts for the preceding patch (or is empty for a merge).
theorem built {dir v id other b changes t p}
    (made : Probe.Built dir v id other b changes t p) :
    ∃ tree dirty staged final more checks calls xs,
      Probe.Saved dir tree b dirty staged final more ∧
      Probe.Children dir more Probe.buckets (sortedByKey final) checks none ∧
      Trial.Series dir b xs more ∧ (xs.flatMap Trial.calls).Sublist staged ∧
      xs.map Trial.raw = (Permit.slots dirty).map Permit.Layout.raw ∧
      let s : Snapshot := ⟨id,other,sortedByKey final⟩
      let root : Trial := ⟨more,snapshot s,p.row.next,calls,p.batch⟩
      Trial.Ran dir root ∧ p.row.next = address (snapshot s) ∧
      ∀ a table prior (front : List Bytes),
        keys (prior ++ List.zipWith (Permit.ofTrial a) (xs ++ [root])
          (Permit.slots dirty ++ [tip s])) =
          (front ++ (ids (Permit.slots dirty) ++ [utf8 p.row.next])).map table →
        keys prior = front.map table ∧ Bound a table xs ∧
          table (utf8 p.row.next) = some (a.code p.row.next) := by
  obtain ⟨old,_,_,_,dirty,staged,final,more,checks,calls,_,_,_,_,_,_,saved,checked,ran,_⟩ := made
  obtain ⟨xs,runs,trace,same,peel⟩ := slots saved
  refine ⟨old.tree,dirty,staged,final,more,checks,calls,xs,saved,checked,runs,trace,same,
    ran,(Trial.proposed ran).1,fun a table prior front eq => ?_⟩
  rw [combine same,List.map_append,List.map_append,List.map_singleton,
    List.zipWith_cons_cons,List.zipWith_nil_left,← List.append_assoc,← List.append_assoc] at eq
  obtain ⟨pre,root⟩ := last eq
  obtain ⟨start,all⟩ := peel a table prior (front.map table) pre
  exact ⟨start,all,root⟩

end Tig.Numbered.BatchKeys
