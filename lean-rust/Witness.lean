import Applied

namespace Tig.Numbered.Grant
open Graph Dictionary

structure Evidence (a : Dictionary) (seed : a.Seeded) (f : Probe.Files) (p : Proposal) : Prop where
  ok : Admitted f p
  cover : a.Covers p.nextView.rows.reverse
  prior : a.CoversGraph f p.prior.log
  target : a.Root (overlay f p.batch) p.row.next
  limit : BoundedObjects (overlay f p.batch)

theorem evidence {f p} (ok : Admitted f p) (closed : ClosedLog f p.prior.log)
    (limit : BoundedObjects (overlay f p.batch)) (a : Dictionary) (seed : a.Seeded) :
    ∃ b, a.Keeps b ∧ ∀ c, b.Keeps c → ∃ sc, Evidence c sc f p := by
  obtain ⟨d,ad,pair⟩ := Dictionary.both closed (ok.1.closed closed) a seed
  obtain ⟨good,more,cover,_⟩ := Dictionary.opened (Permit.reopen ok) d (seed.grow ad)
  refine ⟨_,ad.trans more,fun c keep => ?_⟩
  obtain ⟨old,all⟩ := pair c (more.trans keep)
  exact ⟨good.grow keep,ok,fun s h => (cover s h).keep keep,old,all p.event (.head _),limit⟩

def base (a : Dictionary) (seed : a.Seeded) (f : Probe.Files) (p : Proposal) :=
  (a.disk seed f (overlay f p.batch) p.prior).db

theorem Evidence.initial {a seed f p} (h : Evidence a seed f p) :
    Prefix a f (overlay f p.batch) (base a seed f p) [] [] (base a seed f p) := by
  have all : a.Covers ((p.row,p.target)::p.prior.rows.reverse) := by
    simpa [Proposal.nextView] using h.cover
  have past : a.Covers p.prior.rows.reverse := fun s hit => all s (by simp [symbols,hit])
  have grow := h.ok.1.fresh.preserves (List.Subset.refl _)
  exact start _ grow (consistent seed past h.prior h.ok.2.1 grow).1

-- The numeric permit check is insufficient in isolation. For a prepared
-- row, a successful digest lookup also bounds the key by the finite
-- reverse table. In particular no fallback number can pass here.
theorem digest_bound {a : Dictionary} {g k b}
    (hash : k = (a.codec g).digest b) (nz : k ≠ 0) : k < a.names.length := by
  simp only [codec] at hash
  cases h : a.fetch g b with
  | none => simp [h] at hash; contradiction
  | some raw =>
    cases found : a.lookup (utf8 (address raw)) with
    | none => simp [h,found] at hash; contradiction
    | some i =>
      have eq : k = i := by simpa [h,found] using hash
      exact eq.symm ▸ Dictionary.bounded found

theorem Prepared.bounded {a : Dictionary} {g db xs new next}
    (made : Prepared (a.codec g) db xs new) (pass : xs.all (Permit.permitted next) = true) :
    ∀ x ∈ xs, x.key < a.names.length := by
  induction made with
  | done => simp
  | stage _ ih | reuse _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at pass
    obtain ⟨hash,pos,_⟩ := Graph.accepted (allowed pass.1).1
    exact List.forall_mem_cons.mpr ⟨digest_bound hash pos,ih pass.2⟩

def keys (xs : List Permit.Candidate) := xs.map (fun x => some x.key)
def tokens (a : Dictionary) (ms : List Permit.Layout) :=
  ms.map (fun m => a.lookup (utf8 (address m.raw)))

theorem projected {a : Dictionary} {dir before xs after} {ms : List Permit.Layout}
    (series : Trial.Series dir before xs after)
    (same : xs.map Trial.raw = ms.map Permit.Layout.raw)
    (inside : ∀ x ∈ List.zipWith (Permit.ofTrial a) xs ms, x.key < a.names.length)
    {b} (keep : a.Keeps b) :
    keys (List.zipWith (Permit.ofTrial a) xs ms) = tokens b ms := by
  induction series generalizing ms with
  | nil => cases ms <;> first | rfl | contradiction
  | @cons x xs last ran rest ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      obtain ⟨one,more⟩ := List.cons.inj same
      rw [List.zipWith_cons_cons] at inside ⊢
      have small : a.code x.key < a.names.length := inside _ (.head _)
      have found : a.lookup (utf8 x.key) = some (a.code x.key) := by
        cases hit : a.lookup (utf8 x.key) with
        | none => simp [code,hit] at small; omega
        | some n => cases n with
          | zero => simp [code,hit] at small; omega
          | succ n => simp [code,hit]
      have addr := (Trial.proposed ran).1.trans (congrArg address one)
      have ok := keep _ _ found
      rw [keys,List.map_cons,tokens,List.map_cons]
      rw [List.cons.injEq]
      exact ⟨by simp only [Permit.ofTrial,← addr,ok],ih more (fun y h => inside _ (.tail _ h))⟩

def Tracks (a : Dictionary) (prior : List Permit.Candidate) (names rest : List Bytes)
    (batch : List Permit.Candidate) :=
  ∀ b, a.Keeps b → keys batch ++ rest.map b.lookup = keys prior ++ names.map b.lookup

theorem Tracks.project {a prior names batch b} (h : Tracks a prior names [] batch)
    (keep : a.Keeps b) : keys batch = keys prior ++ names.map b.lookup := by
  simpa using h b keep

theorem Tracks.combine {a b prior mid batch xs ys}
    (first : Tracks a prior xs [] mid) (more : a.Keeps b) (last : Tracks b mid ys [] batch) :
    Tracks b prior (xs ++ ys) [] batch := by
  intro c keep
  rw [last.project keep,first.project (more.trans keep),List.map_append]
  simp [List.append_assoc]

def Witness (dir : UInt32) (t : Trace) (a : Dictionary) (seed : a.Seeded)
    (f : Probe.Files) (p : Proposal) :=
  ∃ xs ms new, Trial.Series dir [] xs p.batch ∧ (xs.flatMap Trial.calls).Sublist t ∧
    xs.map Trial.raw = ms.map Permit.Layout.raw ∧
    let i := a.index seed
    let batch := List.zipWith (Permit.ofTrial a) xs ms
    Tracks a [] (ms.map (fun m => utf8 (address m.raw))) [] batch ∧
    Permit.Fields a p (entries i p.prior.rows.reverse) (Permit.entry i p) (token i p.guardID) ∧
    Applied a seed f p batch new

theorem witness {a seed f p dir t xs new} {ms : List Permit.Layout} (h : Evidence a seed f p)
    (series : Trial.Series dir [] xs p.batch) (calls : (xs.flatMap Trial.calls).Sublist t)
    (same : xs.map Trial.raw = ms.map Permit.Layout.raw)
    (valid : ∀ m ∈ ms, m.Valid p.row.next)
    (made : Prefix a f (overlay f p.batch) (base a seed f p) p.batch
      (List.zipWith (Permit.ofTrial a) xs ms) new)
    (hit : Present a new p.row.next) : Witness dir t a seed f p := by
  obtain ⟨_,allowed⟩ := Permit.rows seed series same valid
  refine ⟨xs,ms,new,series,calls,same,(by
    intro b keep
    simpa [keys,tokens,Function.comp_def] using projected series same (made.prepared.bounded allowed) keep),
    Permit.fields seed p h.cover,applied seed h.ok h.cover h.prior made.prepared hit ?_⟩
  let i := a.index seed
  unfold Permit.authorize
  have passed : (List.zipWith (Permit.ofTrial a) xs ms).all
      (Permit.permitted (Permit.entry (a.index seed) p).next) = true := allowed
  rw [if_pos passed]
  exact (Numbered.proposal i p).2

theorem Witness.within {dir t u a seed f p} (h : Witness dir t a seed f p)
    (sub : t.Sublist u) : Witness dir u a seed f p := by
  obtain ⟨xs,ms,new,series,calls,rest⟩ := h
  exact ⟨xs,ms,new,series,calls.trans sub,rest⟩

end Tig.Numbered.Grant
