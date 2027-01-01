import GenesisOrder
import Existing
import TraceFailure

namespace Tig.BranchDecision
open Numbered WireIndex Publication

variable {dir : UInt32} {v : View} {replay t u : Trace} {name id : String}
  {answer : Result Bytes} {exit : UInt32}

def row (name id : String) : Row := ⟨name,"",id⟩
def live (v : View) (id : String) := Listed (utf8 id) (Existing.events v).reverse
def result (v : View) (name id : String) : Nat :=
  if Existing.latest v name = [] then
    (if utf8 id ∈ (Existing.events v).reverse.map Correspondence.WireEvent.next then 1 else 0)
  else 2

private theorem nonempty {a : Dictionary} {s : String} (seed : a.Seeded) (hit : a.Named s) :
    utf8 s ≠ [] := by
  obtain ⟨_,key⟩ := hit
  intro eq
  rw [eq,seed.1] at key
  cases key

-- Use the very dictionary from cache replay, extended by the target
-- read. No assumption that the view has a nonzero cursor is needed.
theorem exact_code {s} (old : WireCache.Loaded dir replay v)
    (decided : Decided dir v [] (row name id) none t s) :
    code v (row name id) s none = result v name id := by
  obtain ⟨_,_,_,_,_,read,_,_,a,seed,all,_⟩ := old
  obtain ⟨b,next,grow,covered,form,ok,_,checked⟩ := decided.2.2 a seed all
  have aligned := lift_aligned grow (Correspondence.actual seed all)
  have present : (cursor (entries (a.index seed) v.rows.reverse)).1 ≠ 0 := by
    rw [Log.sequence ok]
    have ne := (LogCodec.anchored read).1
    cases eq : v.rows.reverse with
    | nil => simp at eq; simp [eq] at ne
    | cons => simp [entries]
  have ref : b.Named name := covered _ (.head _)
  have key : b.Named id := covered _ (.tail _ (.head _))
  have digest := covered _ (.tail _ (.tail _ (.head _)))
  rw [List.reverse_reverse] at digest
  exact (checked [] rfl).symm.trans (WireCheck.branch_check next aligned ok present
    form.2.1 (nonempty next ref) (nonempty next key) rfl (nonempty next digest) rfl rfl)

def Rejected (answer : Result Bytes) (u : Trace) (exit : UInt32) (e : String) (n : UInt32) :=
  answer = .error e ∧ exit = n ∧ ∃ reply, u = [(⟨.write,2,line (utf8 e)⟩,reply)]

theorem rejected {e n} (sent : Delivered answer u exit) (error : answer = .error e)
    (reason : Tig.status e = n) : Rejected answer u exit e n := by
  subst answer
  exact ⟨rfl,sent.error.1.trans reason,sent.error.2⟩

def Reviewed (dir : UInt32) (v : View) (name id : String) (t : Trace) (n : Nat) :=
  ∃ s, Decided dir v [] (row name id) none t s ∧ code v (row name id) s none = n

def Stage (dir : UInt32) (v : View) (name id : String) (t : Trace)
    (answer : Result Bytes) (u : Trace) (exit : UInt32) :=
  (validRef name = false ∧ t = [] ∧ Rejected answer u exit "invalid ref" 1) ∨
  (validRef name = true ∧
   ((Probe.Walk dir t ∧ NoInstall t ∧
     ((∃ e, Probe.Decoded dir [] id readSnapshot t (.error e) ∧ Rejected answer u exit e 1 ∧
        ∀ f, TreeBacked f id → Probe.Available dir f t → False) ∨
      (Existing.latest v name ≠ [] ∧ Reviewed dir v name id t 2 ∧ Rejected answer u exit "conflict" 3) ∨
      (Existing.latest v name = [] ∧ ¬ live v id ∧ Reviewed dir v name id t 0 ∧
        Rejected answer u exit "invalid publication" 1))) ∨
    (Existing.latest v name = [] ∧ live v id ∧ ∃ work rest p, t = work ++ rest ∧
      Approved dir v [] (row name id) none work p ∧ Permit.Passed dir work p [] ∧
      Recording.Outcome p dir rest answer)))

theorem stage (old : WireCache.Loaded dir replay v)
    (ran : Script.Runs (transact dir (Existing.after (.branch name id) [] v)) t answer)
    (sent : Delivered answer u exit) : Stage dir v name id t answer u exit := by
  obtain ⟨before,out,rest,rfl,run,last⟩ := Writing.completed (writer := fork v name id) ran
  rcases Publication.returned (row := row name id) (by decide) run last with
    ⟨e,_,bad,rfl,err,safe⟩ | ⟨p,rfl,yes,recorded⟩
  · rw [List.append_nil] at safe ⊢
    rcases bad with ⟨invalid,rfl,rfl⟩ | ⟨valid,failed⟩ | ⟨s,decided,why⟩
    · exact .inl ⟨invalid,rfl,rejected sent err rfl⟩
    · cases failed with
      | failed read =>
        exact .inr ⟨valid,.inl ⟨read.walk,safe,.inl ⟨e,read,rejected sent err
          (TraceFailure.target read).2,fun _ tree files => Probe.readable_root read files tree⟩⟩⟩
    have how := exact_code old decided
    refine .inr ⟨decided.1,.inl ⟨decided.2.1.walk,safe,.inr ?_⟩⟩
    unfold result at how
    split at how
    · next free =>
      split at how
      · grind
      · next absent =>
        rcases why with ⟨_,_⟩ | ⟨_,rfl⟩
        · grind
        exact .inr ⟨free,absent,⟨s,decided,how⟩,rejected sent err rfl⟩
    · next taken =>
      have : e = "conflict" := by grind
      subst e
      exact .inl ⟨taken,⟨s,decided,how⟩,rejected sent err rfl⟩
  · have how := (exact_code old yes.2.2.2.2.1).symm.trans yes.2.2.2.2.2
    unfold result at how
    split at how
    · next free =>
      split at how
      · next hit => exact .inr ⟨yes.2.2.2.2.1.1,.inr ⟨free,hit,before,rest,p,rfl,yes,
          Permit.branch run,recorded⟩⟩
      · contradiction
    · contradiction

theorem taken (valid : validRef name = true) (busy : Existing.latest v name ≠ [])
    (h : Stage dir v name id t answer u exit)
    {f} (tree : TreeBacked f id) (files : Probe.Available dir f t) :
    Probe.Walk dir t ∧ NoInstall t ∧ Rejected answer u exit "conflict" 3 := by
  rcases h with ⟨no,_⟩ | ⟨_,⟨walk,safe,fail⟩ | ⟨free,_⟩⟩
  · exact False.elim (Bool.noConfusion (no.symm.trans valid))
  · rcases fail with ⟨_,_,_,bad⟩ | ⟨_,_,conflict⟩ | ⟨free,_⟩
    · exact False.elim (bad f tree files)
    · exact ⟨walk,safe,conflict⟩
    · contradiction
  · contradiction

end Tig.BranchDecision
