import Permit
import Handoff

namespace Tig.Numbered.Permit
open Dictionary

-- Reopening the exact journal in the live image supplies a finite
-- dictionary for both the preceding rows and the proposed one.
def live (p : Proposal) : Image := ⟨p.prior.log,installed p⟩

theorem reopen {p f} (ok : Admitted f p) :
    Probe.inspect ((live p).files (overlay f p.batch)) openView = .ok p.nextView := by
  obtain ⟨ready,ground,empty,encoding⟩ := ok
  apply open_iff.mpr
  refine ⟨p.bytes,by simp [live,Image.files,p.projection],?_,?_⟩
  · simpa [Proposal.nextView,Proposal.bytes] using log_exact empty encoding
  · exact fun b h => ((live p).keeps _).auth (ready.grounded ground b h)

theorem extended_rows (i : Index) (p : Proposal) :
    entries i p.nextView.rows.reverse =
      entry i p :: entries i p.prior.rows.reverse := by
  simp [Proposal.nextView,entries,entry,Proposal.event,bindEvent]

private theorem suffix (xs : List Row) (x : Row) (s : String) :
    lastSeal s (xs ++ [x]) = x.seal (lastSeal s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih => exact ih (y.seal s)

theorem frame {a : Dictionary} (seed : a.Seeded) {bs} (all : a.Covers bs) :
    let rs := entries (a.index seed) bs
    (cursor rs).1 = rs.length ∧
      a.lookup (utf8 (lastSeal "" (bs.reverse.map Prod.fst))) = some (cursor rs).2 := by
  induction bs with
  | nil => exact ⟨rfl,seed.1⟩
  | cons b bs ih =>
    have tail : a.Covers bs := fun s h => all s (by simp [symbols,h])
    refine ⟨congrArg Nat.succ (ih tail).1,?_⟩
    rw [List.reverse_cons,List.map_append,List.map_singleton,suffix]
    exact (all (b.1.seal (lastSeal "" (bs.reverse.map Prod.fst))) (by simp [symbols])).assigned.1

def Fields (a : Dictionary) (p : Proposal) (past : List Entry) (e : Entry) (required : Nat) :=
  let prior := lastSeal "" (p.prior.rows.map Prod.fst)
  let digest := p.row.seal prior
  a.lookup (utf8 p.row.name) = some e.name ∧
  a.lookup (utf8 p.row.expected) = some e.expected ∧
  a.lookup (utf8 p.row.next) = some e.next ∧
  a.lookup (utf8 p.target.first) = some e.first ∧
  a.lookup (utf8 p.target.second) = some e.second ∧
  e.kind = 3 ∧ e.width = p.target.tree.length ∧
  e.seq = past.length + 1 ∧ a.lookup (utf8 prior) = some e.previous ∧
  a.lookup (utf8 digest) = some e.stamp ∧ a.lookup (utf8 digest) = some e.calculated ∧
  a.lookup (utf8 (p.guardID.getD "")) = some required

theorem fields {a : Dictionary} (seed : a.Seeded) (p : Proposal)
    (all : a.Covers p.nextView.rows.reverse) :
    let i := a.index seed
    Fields a p (entries i p.prior.rows.reverse) (entry i p) (token i p.guardID) := by
  have named : a.Covers ((p.row,p.target)::p.prior.rows.reverse) := by
    simpa [Proposal.nextView] using all
  have tail : a.Covers p.prior.rows.reverse := fun s h => named s (by simp [symbols,h])
  obtain ⟨seq,prev⟩ := frame seed tail
  rw [List.reverse_reverse] at prev
  have optional (s : String)
      (h : ∀ t ∈ (if s.isEmpty then none else some s).toList, a.Named t) :
      a.lookup (utf8 s) = some (token (a.index seed) (if s.isEmpty then none else some s)) := by
    split
    · next empty => rw [empty_expected empty]; exact seed.1
    · next present => exact (h s (by simp [present])).assigned.1
  have id := (named p.row.next (by simp [symbols,bindEvent,Row.attach])).assigned.1
  have stamp := (named (p.row.seal (lastSeal "" (p.prior.rows.map Prod.fst))) (by
    simp [symbols])).assigned.1
  refine ⟨(named p.row.name (by simp [symbols,bindEvent,Row.attach])).assigned.1,
    optional _ ?_,id,optional _ ?_,optional _ ?_,rfl,rfl,congrArg Nat.succ seq,prev,stamp,stamp,?_⟩
  · intro s h; exact named s (by simp [symbols,bindEvent,Row.attach,h])
  · intro s h; exact named s (by simp [symbols,bindEvent,Row.attach,h])
  · intro s h; exact named s (by simp [symbols,bindEvent,Row.attach,h])
  · cases g : p.guardID with
    | none => exact seed.1
    | some key => rw [p.guarded g]; exact id

-- Use one finite table for every key, parent, guard and seal. The
-- authoritative numeric row is exactly the one obtained on reopen.
def Checked (dir : UInt32) (t : Trace) (p : Proposal) (ms : List Layout) :=
  ∀ a : Dictionary, a.Seeded →
    ∃ (xs : List Trial) (c : Dictionary) (seed : c.Seeded),
      let i := c.index seed
      let past := entries i p.prior.rows.reverse
      let e := entry i p
      let required := token i p.guardID
      let batch := List.zipWith (ofTrial c) xs ms
      a.Keeps c ∧ c.Covers p.nextView.rows.reverse ∧
      Trial.Series dir [] xs p.batch ∧ (xs.flatMap Trial.calls).Sublist t ∧
      xs.map Trial.raw = ms.map Layout.raw ∧
      batch.map (fun x => some x.key) = ms.map (fun m => c.lookup (utf8 (address m.raw))) ∧
      Fields c p past e required ∧ authorize past e required batch = 1 ∧
      audit past = true ∧ audit (e::past) = true ∧
      ∀ d (later : c.Keeps d), entries (d.index (seed.grow later)) p.nextView.rows.reverse = e::past

theorem checked {dir t p ms f} (success : Passed dir t p ms) (ok : Admitted f p) :
    Checked dir t p ms := by
  intro a seed
  obtain ⟨xs,b,series,calls,same,_,keep,later⟩ := success a seed
  obtain ⟨sc,more,all,replay,stable⟩ := Dictionary.opened (reopen ok) b (seed.grow keep)
  obtain ⟨_,keys,prior,authorized⟩ := later _ more
  rw [extended_rows] at replay
  refine ⟨xs,_,sc,fun k n hit => more _ _ (keep k n hit),all,series,calls,same,keys,
    fields sc p all,authorized,prior,replay,?_⟩
  intro d growth
  rw [← stable d growth,extended_rows]

theorem Passed.within {dir t u p ms} (h : Passed dir t p ms) (part : List.Sublist t u) :
    Passed dir u p ms := by
  intro a seed
  obtain ⟨xs,b,series,calls,rest⟩ := h a seed
  exact ⟨xs,b,series,calls.trans part,rest⟩

private theorem writer {dir t p f data v} {c : Command}
    (built : Prepared f data p c v)
    (run : Script.Runs ((c.plan data).run dir) t (.ok (.publish p))) :
    ∃ ms, Passed dir t p ms := by
  cases built with
  | init =>
    rw [Command.plan] at run
    obtain ⟨_,_,_,rfl,first,tail⟩ := Probe.split_run run
    cases tail
    exact ⟨_,(genesis first).within (List.sublist_append_left _ _)⟩
  | branch =>
    rw [Command.plan] at run
    obtain ⟨_,_,_,rfl,_,tail⟩ := Probe.split_run run
    obtain ⟨_,_,_,rfl,first,tail⟩ := Probe.split_run tail
    cases tail
    exact ⟨_,(branch first).within
      ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))⟩
  | edit =>
    rw [Command.plan,EditCommand.plan] at run
    obtain ⟨_,_,_,rfl,_,tail⟩ := Probe.split_run run
    obtain ⟨_,_,_,rfl,first,tail⟩ := Probe.split_run tail
    cases tail
    obtain ⟨_,_,_,_,h⟩ := patch first
    exact ⟨_,h.within ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))⟩
  | merge =>
    rw [Command.plan,mergePlan] at run
    obtain ⟨_,_,_,rfl,_,tail⟩ := Probe.split_run run
    obtain ⟨_,_,_,rfl,first,tail⟩ := Probe.split_run tail
    cases tail
    obtain ⟨_,_,h⟩ := Permit.merge first
    exact ⟨_,h.within ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))⟩

theorem planner {dir t p f data} {c : Command}
    (run : Script.Runs ((c.plan data).run dir) t (.ok (.publish p)))
    (reads : Probe.Reads dir f t)
    (healthy : ∀ v, Probe.inspect f openView = .ok v → ClosedLog f v.log)
    (limit : BoundedObjects (overlay f p.batch)) :
    Admitted f p ∧ ∃ ms, Checked dir t p ms := by
  obtain ⟨v,built⟩ := Command.produced (Probe.reads_refine _ (names_consistent f) run reads)
  have old : ClosedLog f v.log := by
    cases built with
    | init => simp [ClosedLog,View.log,events,View.blank]
    | branch disk _ | edit disk _ | merge disk _ => exact healthy _ (open_iff.mpr disk)
  obtain ⟨_,ok,_⟩ := built.certified old limit
  obtain ⟨ms,pass⟩ := writer built run
  exact ⟨ok,ms,checked pass ok⟩

end Tig.Numbered.Permit
