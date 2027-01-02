import BarrierEffect

namespace Tig.Power
open Tx Numbered Continuity

variable {dir : UInt32} {v : View} {replay work t : Trace} {name id : String}
  {c : Command} {data : Bytes} {answer : Answer} {f : Probe.Files}

private theorem extend {idx : Tig.Index} {key s} (old : Supported f idx)
    (auth : Authenticated f key s) : Supported f ((key,s)::idx) := by
  intro q u hit
  by_cases eq : q = key
  · subst q
    simp [List.lookup] at hit
    cases hit; exact auth
  · simp [List.lookup,beq_eq_false_iff_ne.mpr eq] at hit
    exact old _ _ hit

theorem visited {bs idx} (seen : WireCache.Visited dir bs idx t) :
    Probe.Walk dir t ∧ (Probe.Stable dir f t → Grounded f bs ∧ Supported f idx) := by
  induction seen with
  | start => exact ⟨.still,by simp [Grounded,Supported]⟩
  | hit r _ hit ih =>
    refine ⟨ih.1,fun stable => ?_⟩
    obtain ⟨old,known⟩ := ih.2 stable
    have auth := known _ _ hit
    exact ⟨List.forall_mem_cons.mpr ⟨auth,old⟩,extend known auth⟩
  | read r _ _ read ih =>
    refine ⟨ih.1.join read.walk,fun stable => ?_⟩
    obtain ⟨earlier,now⟩ := stable.split ih.1 read.walk
    obtain ⟨old,known⟩ := ih.2 earlier
    obtain ⟨raw,got,digest,parse⟩ := read.success
    have file := now.probe got
    rw [(snapshot_inverse parse).1] at file digest parse
    have auth : Authenticated f _ _ := ⟨file,digest,parse⟩
    exact ⟨List.forall_mem_cons.mpr ⟨auth,old⟩,extend known auth⟩

-- The journal and the object suffix are chosen once per execution. Only
-- the cache reads need to be stable in a later object map.
def Replayed (dir : UInt32) (v : View) (replay : Trace) (raw : Bytes) (objects : Trace) :=
  (∃ get, replay = get ++ objects ∧ Script.Runs ((Probe.get "journal").run dir) get (.ok (some raw))) ∧
  readLog raw = .ok (v.rows.map Prod.fst) ∧ Probe.Walk dir objects ∧
  Script.Runs ((attachRows [] (v.rows.map Prod.fst)).run dir) objects (.ok v.rows) ∧
  ∀ f, Probe.Stable dir f objects → Grounded f v.rows ∧
    Correspondence.Admits f (MergeDecision.events v)

theorem replayed (loaded : WireCache.Loaded dir replay v) :
    ∃ raw objects, Replayed dir v replay raw objects := by
  obtain ⟨get,objects,raw,eq,file,read,walk,rows,a,seed,_,old,table,ids,cache,_⟩ := loaded
  refine ⟨raw,objects,⟨get,eq,file⟩,read,walk,rows,fun f stable => ?_⟩
  obtain ⟨_,idx,h⟩ := WireCache.attach rows
  have good := ((visited h).2 stable).1
  refine ⟨fun pair mem => good pair (List.mem_reverse.mpr mem),?_⟩
  exact Correspondence.admits seed (by rw [MergeDecision.events,List.reverse_reverse]; exact old.aligned)
    (WireCache.backed cache stable) old.passed

def Continues (dir : UInt32) (work : Trace) (raw : Bytes) (phase : Phase) :=
  ∀ (image : Trace → Probe.Files) (before : Trace) (start : Version) (s : State),
    Run start s → raw = s.2.1 → Extends s.2.2 (image before) →
    Compatible image dir before work phase →
    Run start (advance image before s phase) ∧
      Extends (advance image before s phase).2.2 (image (before ++ work))

def Continued (c : Command) (data : Bytes) (name id : String) (dir : UInt32)
    (t : Trace) (answer : Answer) :=
  ∃ replay work v front a seed raw objects phase,
    t = replay ++ work ∧ Source c dir replay v front a seed ∧ Replayed dir v replay raw objects ∧
    Call (transact dir (Tx.dispatch c data v)) work answer ∧
    Effect dir v front a seed name id work answer (Tx.Consequence v a seed data c) phase ∧
    Continues dir work raw phase

theorem continue_call (old : c.create = false) (call : Action c data name id dir t answer) :
    Continued c data name id dir t answer := by
  obtain ⟨replay,work,v,front,a,seed,rfl,origin,ran,showing⟩ := call
  have source := origin.2
  rw [if_neg (by simp [old])] at source
  obtain ⟨raw,objects,read⟩ := replayed source.1
  obtain ⟨phase,effect⟩ := classify showing
  refine ⟨replay,work,v,front,a,seed,raw,objects,phase,rfl,origin,read,ran,effect,?_⟩
  intro image before start s past eq grow host
  have decoded := read.2.1
  rw [eq] at decoded
  obtain ⟨step,more⟩ := transition effect image before s decoded grow host
  exact ⟨past.more step,more⟩

theorem pending_step (old : c.create = false) (call : Action c data name id dir t none) :
    Continued c data name id dir t none := continue_call old call

theorem returned_step {result} (old : c.create = false)
    (call : Action c data name id dir t (some result)) :
    Continued c data name id dir t (some result) := continue_call old call

end Tig.Power
