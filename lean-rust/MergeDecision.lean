import PatchDecision
import MergeSource

namespace Tig.MergeDecision
open Numbered WireFrame WireCache MergeSource Ancestry

variable {dir : UInt32} {v : View} {name id other : String} {g : Option String}
  {t replay : Trace} {out : Result Proposal} {p : Proposal}

def events (v : View) := (written (v.rows.map Prod.fst)).reverse

-- Keep the very same table and sequence of cache misses from opening
-- the repository through base selection and the three manifest reads.
def Source (dir : UInt32) (replay : Trace) (v : View) (d : Dictionary) (seed : d.Seeded) :=
  let rs := numbered (d.index seed) v
  let stamp := lastSeal "" (v.rows.map Prod.fst)
  d.Covers v.rows.reverse ∧ ∃ pre after table ids,
    replay = pre ++ after ∧ Cached d dir [] rs table ids after ∧
    Replayed d d (events v) (utf8 stamp) rs (utf8 stamp) ids

theorem source (loaded : Loaded dir replay v) :
    ∃ (d : Dictionary) (seed : d.Seeded), Source dir replay v d seed := by
  obtain ⟨pre,after,_,eq,_,_,_,_,d,seed,all,_,table,ids,cache,replayed⟩ := loaded
  exact ⟨d,seed,all,pre,after,table,ids,eq,cache,replayed⟩

variable {d : Dictionary} {seed : d.Seeded}

def valid (g : Option String) := g.any (fun key => !hexWord 64 key) = false

def Stopped (d : Dictionary) (seed : d.Seeded) (dir : UInt32) (v : View)
    (name id other : String) (g : Option String) (t : Trace) (e : String) :=
  (Probe.Precheck v name id = some e ∧ t = []) ∨
    (PatchDecision.Passed v name id ∧
     ((¬ valid g ∧ t = [] ∧ e = "invalid required ID") ∨
      (valid g ∧ BeforeEdit d (events v) (numbered (d.index seed) v) dir v id other t e)))

def Started (d : Dictionary) (seed : d.Seeded) (dir : UInt32) (v : View)
    (name id other : String) (g : Option String) (t : Trace) (changes : Changes) (tail : Trace) :=
  PatchDecision.Passed v name id ∧ valid g ∧ ∃ pre, t = pre ++ tail ∧ Probe.Walk dir pre ∧
    Inputs d (events v) (numbered (d.index seed) v) dir v id other pre changes

theorem planned (old : Source dir replay v d seed)
    (run : Script.Runs ((v.mergeInto name id other g).run dir) t out) :
    (∃ e, out = .error e ∧ Stopped d seed dir v name id other g t e) ∨
    ∃ changes tail, Started d seed dir v name id other g t changes tail ∧
      Probe.EditTrace dir v name id other g [] changes tail out := by
  have observed := (preflight run).2
  split at observed
  · next check => exact .inl ⟨_,observed.2,.inl ⟨check,observed.1⟩⟩
  · next check =>
    split at observed
    · next wrong =>
      exact .inl ⟨_,observed.2,.inr ⟨PatchDecision.passed check,
        .inl ⟨by simp [valid,wrong],observed.1,rfl⟩⟩⟩
    · next good =>
      have guard := Bool.eq_false_iff.mpr good
      obtain ⟨all,_,_,_,_,_,cache,replayed⟩ := old
      rcases plan_inputs seed all replayed cache run check guard with
        ⟨e,eq,bad⟩ | ⟨changes,_,tail,eq,walk,inputs,edit⟩
      · exact .inl ⟨e,eq,.inr ⟨PatchDecision.passed check,.inr ⟨guard,bad⟩⟩⟩
      · exact .inr ⟨changes,tail,⟨PatchDecision.passed check,guard,_,eq,walk,inputs⟩,edit⟩

def Accepted (d : Dictionary) (seed : d.Seeded) (dir : UInt32) (v : View)
    (name id other : String) (g : Option String) (t : Trace) (p : Proposal) :=
  ∃ changes tail, Started d seed dir v name id other g t changes tail ∧
    EditDecision.Accepted dir v name id other g [] changes tail p ∧
    ∃ dirty tree, Permit.Passed dir t p (Permit.layouts [] dirty ⟨id,other,sortedByKey tree⟩)

theorem approved (old : Source dir replay v d seed)
    (run : Script.Runs ((v.mergeInto name id other g).run dir) t (.ok p)) :
    Accepted d seed dir v name id other g t p := by
  rcases planned old run with ⟨_,bad,_⟩ | ⟨changes,tail,start,edit⟩
  · contradiction
  exact ⟨changes,tail,start,EditDecision.approved_edit edit,Permit.merge run⟩

theorem returned {answer} (old : Source dir replay v d seed)
    (h : Script.Runs (transact dir (Writing.submit (v.mergeInto name id other g))) t answer) :
    (∃ e, answer = .error e ∧ Probe.Walk dir t ∧
      (Stopped d seed dir v name id other g t e ∨
        ∃ changes tail, Started d seed dir v name id other g t changes tail ∧
          EditDecision.Rejected dir v name id other g [] changes tail e)) ∨
    ∃ pre p rest, t = pre ++ rest ∧ Accepted d seed dir v name id other g pre p ∧
      Recording.Outcome p dir rest answer := by
  obtain ⟨_,out,_,rfl,run,last⟩ := Writing.completed h
  rcases planned old run with ⟨e,rfl,bad⟩ | ⟨changes,tail,start,edit⟩
  · cases last; rw [List.append_nil]; exact .inl ⟨_,rfl,Probe.walk run,.inl bad⟩
  rcases EditDecision.returned edit last with ⟨e,rfl,bad,rfl,rfl⟩ | ⟨p,rfl,_,done⟩
  · rw [List.append_nil]
    exact .inl ⟨e,rfl,Probe.walk run,.inr ⟨changes,tail,start,bad⟩⟩
  · exact .inr ⟨_,p,_,rfl,approved old run,done⟩

theorem order {bytes} (old : Source dir replay v d seed)
    (h : Script.Runs (transact dir (Writing.submit (v.mergeInto name id other g))) t (.ok bytes)) :
    ∃ pre p rest sync, t = pre ++ rest ∧ Accepted d seed dir v name id other g pre p ∧
      (g = none ∨ g = some p.row.next) ∧ validRef name = true ∧ bytes = idLine p.row.next ∧
      OrderedInstall.Ordered p dir rest sync ∧ sync.errno = 0 := by
  obtain ⟨_,out,_,rfl,run,last⟩ := Writing.completed h
  rcases planned old run with ⟨_,rfl,_⟩ | ⟨_,_,_,edit⟩
  · cases last
  obtain ⟨p,rfl,_,agreed,ref,body,sync,done,ok⟩ := EditDecision.order edit last
  exact ⟨_,p,_,sync,rfl,approved old run,agreed,ref,body,done,ok⟩

theorem active {w q k z} (old : Source dir replay v d seed)
    (cut : Script.At (transact dir (Writing.submit (v.mergeInto name id other g)))
      w t (.ask q k) z) :
    (PatchDecision.Passed v name id ∧ valid g ∧ Probe.Active dir t q ∧
      ∃ shared, Tig.base v.log id other = .ok shared ∧
        Selected d (events v) (numbered (d.index seed) v) id other shared ∧
        Probe.Pointed.AtMerge dir v name shared id other g t q) ∨
    ∃ p pre tail r, t = pre ++ tail ∧ Accepted d seed dir v name id other g pre p ∧
      Script.Partial (p.install dir) (tail ++ [(q,r)]) := by
  rcases Writing.active cut with h | ⟨p,pre,tail,r,eq,ran,part⟩
  · obtain ⟨current,guard,shared,chosen,now⟩ := h.merge
    obtain ⟨cover,_,_,table,_,_,cache,replayed⟩ := old
    have fields := Correspondence.complete replayed.fields
    rw [List.reverse_reverse] at fields
    have bound := cache_bound cache (fun i => (table i).getD (0,0,0,0)) (fun _ _ x => by simp [x])
    exact .inl ⟨PatchDecision.passed current,guard,h.active (Probe.Objects.merging _ _ _ _ _),
      shared,chosen,selected seed cover fields bound chosen,now⟩
  · exact .inr ⟨p,pre,tail,r,eq,approved old ran,part⟩

end Tig.MergeDecision
