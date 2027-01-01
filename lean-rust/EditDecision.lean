import PlannerWalk
import GenesisOrder

namespace Tig.EditDecision
open Numbered Publication

variable {dir : UInt32} {v : View} {name id other : String} {g : Option String}
  {b pending : Batch} {changes : Changes} {t rest review : Trace} {key : String}
  {out : Result Proposal} {p : Proposal}

def Ready (dir : UInt32) (v : View) (id other : String) (g : Option String)
    (b : Batch) (changes : Changes) (t : Trace) (pending : Batch) (key : String) :=
  Planning.Candidate dir v id other b changes t pending key ∧
  (g = none ∨ g = some key) ∧ g ≠ some "" ∧
  ∃ dirty tree, Aligned dirty ∧
    let s : Snapshot := ⟨id,other,sortedByKey tree⟩
    key = address (snapshot s) ∧
    Planning.Named dir b t pending (Permit.slots dirty ++ [Grant.tip s]) key

theorem ready (built : Planning.Candidate dir v id other b changes t pending key)
    (agreed : g = none ∨ g = some key) : Ready dir v id other g b changes t pending key := by
  refine ⟨built,agreed,?_,built.named⟩
  obtain ⟨_,_,_,hash,_⟩ := built.named
  rcases agreed with rfl | rfl
  · simp
  · rw [hash]
    intro blank
    have len := (address_length _).symm.trans (congrArg String.length (Option.some.inj blank))
    exact (by decide : (64 : Nat) ≠ "".length) len

def Rejected (dir : UInt32) (v : View) (name id other : String) (g : Option String)
    (b : Batch) (changes : Changes) (t : Trace) (e : String) :=
  Planning.FailedPreparation dir v id other b changes t e ∨
  (∃ pending key required, Planning.Candidate dir v id other b changes t pending key ∧
    g = some required ∧ required ≠ key ∧ e = "conflict") ∨
  ∃ pre last pending key, t = pre ++ last ∧ Ready dir v id other g b changes pre pending key ∧
    Refused dir v pending ⟨name,id,key⟩ g last e

def Accepted (dir : UInt32) (v : View) (name id other : String) (g : Option String)
    (b : Batch) (changes : Changes) (t : Trace) (p : Proposal) :=
  Probe.Built dir v id other b changes t p ∧
  ∃ pre last, t = pre ++ last ∧ Ready dir v id other g b changes pre p.batch p.row.next ∧
    Approved dir v p.batch ⟨name,id,p.row.next⟩ g last p

theorem decide_edit (h : Probe.EditTrace dir v name id other g b changes t out) :
    (∃ e, out = .error e ∧ Rejected dir v name id other g b changes t e) ∨
    ∃ p, out = .ok p ∧ Accepted dir v name id other g b changes t p := by
  rcases Planning.split_edit h with ⟨e,eq,bad⟩ | ⟨pre,last,pending,key,eq,built,next⟩
  · exact .inl ⟨e,eq,.inl bad⟩
  unfold Probe.Guarded at next
  split at next
  · next wrong =>
    obtain ⟨rfl,fail⟩ := next
    rw [List.append_nil] at eq
    subst t
    cases g with
    | none => contradiction
    | some required =>
      exact .inl ⟨_,fail,.inr (.inl ⟨_,_,_,built,rfl,by simpa using wrong,rfl⟩)⟩
  · next same =>
    have agreed : g = none ∨ g = some key := by
      cases g with
      | none => exact .inl rfl
      | some x => exact .inr (congrArg some (by simpa using same : x = key))
    have ok := ready built agreed
    rcases Publication.decision ok.2.2.1 next with ⟨e,rfl,bad⟩ | ⟨p,rfl,approval⟩
    · exact .inl ⟨e,rfl,.inr (.inr ⟨_,_,_,_,eq,ok,bad⟩)⟩
    · refine .inr ⟨p,rfl,h.built,pre,last,eq,?_⟩
      rw [approval.2.1,approval.2.2.1]
      exact ⟨ok,approval⟩

theorem returned {answer} (h : Probe.EditTrace dir v name id other g b changes t out)
    (last : Script.Runs (finish dir (out.map Plan.publish)) rest answer) :
    (∃ e, out = .error e ∧ Rejected dir v name id other g b changes t e ∧
      rest = [] ∧ answer = .error e) ∨
    ∃ p, out = .ok p ∧ Accepted dir v name id other g b changes t p ∧
      Recording.Outcome p dir rest answer := by
  rcases decide_edit h with ⟨e,rfl,bad⟩ | ⟨p,rfl,yes⟩
  · cases last; exact .inl ⟨_,rfl,bad,rfl,rfl⟩
  · exact .inr ⟨p,rfl,yes,Recording.recorded (finish_cases last)⟩

theorem approved_edit (h : Probe.EditTrace dir v name id other g b changes t (.ok p)) :
    Accepted dir v name id other g b changes t p := by
  rcases decide_edit h with ⟨_,bad,_⟩ | ⟨_,eq,ok⟩
  · contradiction
  · cases eq; exact ok

theorem order {bytes} (h : Probe.EditTrace dir v name id other g b changes t out)
    (last : Script.Runs (finish dir (out.map Plan.publish)) rest (.ok bytes)) :
    ∃ p, out = .ok p ∧ Accepted dir v name id other g b changes t p ∧
      (g = none ∨ g = some p.row.next) ∧ validRef name = true ∧ bytes = idLine p.row.next ∧
      ∃ sync, OrderedInstall.Ordered p dir rest sync ∧ sync.errno = 0 := by
  cases out with
  | error => cases last
  | ok p =>
    have yes := approved_edit h
    obtain ⟨_,_,_,built,ok⟩ := yes.2
    exact ⟨p,rfl,yes,built.2.1,ok.2.2.2.2.1.1,OrderedInstall.receipt (p := p) last⟩

-- Reserve the snapshot token before numbering the trials. The table
-- subsequently extended by the target read must retain that exact number.
-- A caller may supply an earlier batch, e.g. the blobs of a patch.
theorem authorized {row : Row} {ms : List Permit.Layout}
    (names : Planning.Named dir b t pending ms row.next)
    (yes : Approved dir v pending row g review p)
    (a : Dictionary) (seed : a.Seeded) (covered : a.Covers v.rows.reverse)
    (prior : List Permit.Candidate) :
    let rs := entries (a.index seed) v.rows.reverse
    ∃ (d c : Dictionary) (sc : c.Seeded) (xs : List Trial),
      let checked := List.zipWith (Permit.ofTrial d) xs ms
      let e := ReviewFields.stamped (c.index sc) v row p.target
      let required := token (c.index sc) g
      a.Keeps d ∧ d.Keeps c ∧ c.Covers ((row,p.target)::v.rows.reverse) ∧
      Trial.Series dir b xs pending ∧ (xs.flatMap Trial.calls).Sublist t ∧
      xs.map Trial.raw = ms.map Permit.Layout.raw ∧
      pending = (Trial.additions xs).reverse ++ b ∧
      Grant.Tracks c prior (Planning.names (ms.map Permit.Layout.raw)) [] (prior ++ checked) ∧
      ReviewFields.Form dir pending review v row g c rs e required ∧
      audit rs = true ∧ checked.all (Permit.permitted e.next) = true ∧
      (prior.all (Permit.permitted e.next) = true →
        Permit.authorize rs e required (prior ++ checked) = 1) := by
  intro rs
  obtain ⟨_,_,_,_,⟨_,read,numbered⟩,ok⟩ := yes
  obtain ⟨raw,_,hash,_⟩ := read.success
  have ne : row.next ≠ "" := by
    intro blank
    have len := (address_length raw).symm.trans (congrArg String.length (hash.trans blank))
    exact (by decide : (64 : Nat) ≠ "".length) len
  obtain ⟨assigned,added,_⟩ := a.interned (utf8 row.next)
  obtain ⟨d,xs,grow,series,part,same,batch,allowed,tracked⟩ :=
    names _ (seed.grow added) prior
  have keep := added.trans grow
  have named := Dictionary.named (seed.grow keep) row.next ne ⟨_,grow _ _ assigned⟩
  have all : d.Covers v.rows.reverse := by
    intro s mem
    obtain ⟨n,h⟩ := covered s mem
    exact ⟨n,keep _ _ h⟩
  obtain ⟨c,sc,later,cover,form,auditOk,_,accept⟩ := numbered d (seed.grow keep) all
  rw [Dictionary.stable later named] at allowed
  refine ⟨d,c,sc,xs,keep,later,cover,series,part,same,batch,
    fun x further => tracked x (later.trans further),?_⟩
  have old : rs = entries (d.index (seed.grow keep)) v.rows.reverse :=
    Dictionary.entries_kept seed keep covered
  rw [old]
  exact ⟨form,auditOk,allowed,fun prev =>
    (accept _ (by rw [List.all_append]; exact Bool.and_eq_true_iff.mpr ⟨prev,allowed⟩)).trans ok⟩

-- The final request is outstanding. The existential reply is used
-- solely to witness a prefix of the script, never as an observed result.
theorem active {w q k z}
    (cut : Script.At (transact dir (Writing.submit (v.edit name id other g b changes)))
      w t (.ask q k) z) :
    Probe.Active dir t q ∨
    ∃ p pre tail r, t = pre ++ tail ∧ Accepted dir v name id other g b changes pre p ∧
      Script.Partial (p.install dir) (tail ++ [(q,r)]) := by
  rcases Writing.active cut with h | ⟨p,pre,tail,r,eq,ran,part⟩
  · exact .inl (h.active (Probe.Objects.edit _ _ _ _ _ _ _))
  · exact .inr ⟨p,pre,tail,r,eq,approved_edit (Probe.edit_trace ran),part⟩

end Tig.EditDecision
