import ReviewFields
import OrderedInstall

namespace Tig.Numbered.Publication
open ReviewFields

variable {dir : UInt32} {v : View} {pending : Batch} {row : Row} {g : Option String}
  {t rest : Trace} {out : Result Proposal} {p : Proposal}

def code (v : View) (row : Row) (s : Snapshot) (g : Option String) :=
  status v.log (row.attach s) g

def Decided (dir : UInt32) (v : View) (pending : Batch) (row : Row) (g : Option String)
    (t : Trace) (s : Snapshot) :=
  validRef row.name = true ∧ Probe.Decoded dir pending row.next readSnapshot t (.ok s) ∧
  ReviewFields.Numbered dir pending t v row g s

def Approved (dir : UInt32) (v : View) (pending : Batch) (row : Row) (g : Option String)
    (t : Trace) (p : Proposal) :=
  p.prior = v ∧ p.batch = pending ∧ p.row = row ∧ p.guardID = g ∧
  Decided dir v pending row g t p.target ∧ code v row p.target g = 1

def Refused (dir : UInt32) (v : View) (pending : Batch) (row : Row) (g : Option String)
    (t : Trace) (e : String) :=
  (validRef row.name = false ∧ t = [] ∧ e = "invalid ref") ∨
  (validRef row.name = true ∧ Access.Targeted Dictionary.empty dir pending row.next t (.error e)) ∨
  ∃ s, Decided dir v pending row g t s ∧
    (((code v row s g = 2 ∨ code v row s g = 3) ∧ e = "conflict") ∨
     (code v row s g = 0 ∧ e = "invalid publication"))

-- The numeric 2 (CAS) and 3 (guard) both become the same CLI conflict.
theorem decision (guard : g ≠ some "") (h : Probe.Review dir v pending row g t out) :
    (∃ e, out = .error e ∧ Refused dir v pending row g t e) ∨
    ∃ p, out = .ok p ∧ Approved dir v pending row g t p := by
  rcases h with ⟨bad,rfl,rfl⟩ | ⟨valid,⟨e,rfl,failed⟩ | ⟨s,read,result⟩⟩
  · exact .inl ⟨_,rfl,.inl ⟨bad,rfl,rfl⟩⟩
  · exact .inl ⟨e,rfl,.inr (.inl ⟨valid,.failed failed⟩)⟩
  have reached : Decided dir v pending row g t s :=
    ⟨valid,read,numbered valid read guard⟩
  have bounded : code v row s g ≤ 3 := by
    unfold code status
    split
    · decide
    split
    · split <;> decide
    · decide
  rw [verdict] at result
  unfold code at bounded
  generalize eq : status v.log (row.attach s) g = n at result bounded
  have same : code v row s g = n := eq
  have cases' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases' with rfl | rfl | rfl | rfl
  · exact .inl ⟨_,result,.inr (.inr ⟨s,reached,.inr ⟨same,rfl⟩⟩)⟩
  · obtain ⟨p,rfl,prior,cmd,batch,target,required⟩ := result
    subst s
    exact .inr ⟨p,rfl,prior,batch,cmd,required,reached,same⟩
  · exact .inl ⟨_,result,.inr (.inr ⟨s,reached,.inl ⟨.inl same,rfl⟩⟩)⟩
  · exact .inl ⟨_,result,.inr (.inr ⟨s,reached,.inl ⟨.inr same,rfl⟩⟩)⟩

theorem approved (h : Script.Runs ((prepare v pending row g).run dir) t (.ok p)) :
    Approved dir v pending row g t p := by
  have guard : g ≠ some "" := by
    obtain ⟨_,cmd,_,required⟩ := Trial.prepared h
    obtain ⟨_,_,_,_,_,_,hash,_⟩ := Probe.target h
    intro blank
    have empty := p.guarded (required.trans blank)
    have len := (address_length _).symm.trans (congrArg String.length hash)
    rw [← cmd,← empty] at len
    exact (by decide : (64 : Nat) ≠ "".length) len
  rcases decision guard (Probe.review h) with ⟨_,bad,_⟩ | ⟨_,eq,good⟩
  · contradiction
  · cases eq; exact good

theorem recording (h : Script.Runs ((prepare v pending row g).run dir) t (.ok p))
    (cut : Script.Partial (finish dir (.ok (.publish p))) rest) :
    Approved dir v pending row g t p ∧ Script.Partial (p.install dir) rest :=
  ⟨approved h,partial_install cut⟩

theorem returned {answer} (guard : g ≠ some "")
    (h : Script.Runs ((prepare v pending row g).run dir) t out)
    (last : Script.Runs (finish dir (out.map Plan.publish)) rest answer) :
    (∃ e, out = .error e ∧ Refused dir v pending row g t e ∧ rest = [] ∧
      answer = .error e ∧ NoInstall (t ++ rest)) ∨
    ∃ p, out = .ok p ∧ Approved dir v pending row g t p ∧ Recording.Outcome p dir rest answer := by
  rcases decision guard (Probe.review h) with ⟨e,rfl,refused⟩ | ⟨p,rfl,good⟩
  · cases last
    exact .inl ⟨e,rfl,refused,rfl,rfl,by rw [List.append_nil]; exact (Probe.readonly _ _ h).safe⟩
  · exact .inr ⟨p,rfl,good,Recording.recorded (finish_cases last)⟩

theorem order {bytes}
    (h : Script.Runs ((prepare v pending row g).run dir) t out)
    (last : Script.Runs (finish dir (out.map Plan.publish)) rest (.ok bytes)) :
    ∃ p, out = .ok p ∧ Approved dir v pending row g t p ∧ bytes = idLine row.next ∧
      ∃ sync, OrderedInstall.Ordered p dir rest sync ∧ sync.errno = 0 := by
  cases out with
  | error => cases last
  | ok p =>
    obtain ⟨body,order⟩ := OrderedInstall.receipt (p := p) last
    have yes := approved h
    exact ⟨p,rfl,yes,by rw [body,yes.2.2.1],order⟩

end Tig.Numbered.Publication
