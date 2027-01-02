import RetainedVersion

namespace Tig.Power
open Tx Numbered Continuity

variable {c : Command} {data : Bytes} {dir : UInt32} {v : View} {front : Bytes}
  {a : Dictionary} {seed : a.Seeded} {name id : String} {replay objects t reads ops : Trace}
  {answer : Answer} {check : Meaning} {p : Proposal} {sync : Bool} {f g : Probe.Files}

def Input (c : Command) (dir : UInt32) (replay : Trace) (v : View) (objects : Trace) :=
  if c.create then replay = [] ∧ v = .blank ∧ objects = []
  else ∃ raw, Replayed dir v replay raw objects

def Reads (c : Command) (dir : UInt32) (objects : Trace) (f : Probe.Files) :=
  c.create = true ∨ Probe.Stable dir f objects

theorem input (h : Source c dir replay v front a seed) : ∃ objects, Input c dir replay v objects := by
  have source := h.2
  unfold Input
  by_cases init : c.create = true
  · rw [if_pos init] at source
    exact ⟨[],by rw [if_pos init]; exact ⟨source.1,source.2.1,rfl⟩⟩
  · rw [if_neg init] at source
    obtain ⟨raw,objects,seen⟩ := replayed source.1
    exact ⟨objects,by rw [if_neg init]; exact ⟨raw,seen⟩⟩

theorem grounded (h : Input c dir replay v objects) (stable : Reads c dir objects f) :
    Grounded f v.rows := by
  unfold Input at h
  split at h
  · obtain ⟨_,rfl,_⟩ := h
    simp [View.blank,Grounded]
  · next old =>
    obtain ⟨_,seen⟩ := h
    exact (seen.2.2.2.2 f (stable.resolve_left old)).1

-- The effect, its replay and its object prefix must all be the ones
-- chosen before the host image, even for an unacknowledged rename.
theorem visible_restart (load : Input c dir replay v objects)
    (effect : Effect dir v front a seed name id t answer check (.published reads ops p sync))
    (image : Trace → Probe.Files) (before : Trace) (s : State)
    (host : Compatible image dir before t (.published reads ops p sync)) :
    let prior := image (before ++ reads)
    let final := image (before ++ reads ++ ops)
    (advance image before s (.published reads ops p sync)).2 = (p.bytes,final) ∧
    (Closed prior (v.rows.map Prod.fst) → check prior final p ∧
      (Reads c dir objects prior → Retained final p.bytes name id p.row.next)) := by
  cases effect with
  | published tried _ _ _ _ _ _ post =>
    obtain ⟨_,stable,honors,limit,_⟩ := host
    obtain ⟨files,_,meaning⟩ := post image _ stable honors limit
    obtain ⟨rfl,rfl,rfl,_,_,_,_,written⟩ := tried
    refine ⟨by rw [publication],fun closed =>
      ⟨meaning closed,fun prior => retained written.2.1 files closed (grounded load prior)⟩⟩

-- Acknowledgement settles the update unconditionally. Survival of
-- the path requires closure, but no replay-stability hypothesis.
def Future (g : Probe.Files) (p : Proposal) :=
  ∀ (later : State) (disk : Probe.Files), Run (p.bytes,g) later → Extends later.2.2 disk →
    Survived g disk later.2.1 (p.prior.rows.map Prod.fst ++ [p.row]) p.row.name p.row.next

theorem future (step : Wire.Update p) (files : Installed f g p)
    (closed : Closed f (p.prior.rows.map Prod.fst)) : Future g p := by
  intro later disk run grow
  exact survived step files closed (History.unchanged (both run).2 grow)

def Receipt (dir : UInt32) (p : Proposal) (reads ops t : Trace) :=
  ∃ mid last first journal final,
    t = reads ++ (ops ++ (⟨.sync,dir,[]⟩,first)::(journal ++ [(⟨.sync,dir,[]⟩,final)])) ∧
    Step.Completed dir 0 (objectSteps p.batch) ops mid ∧ first.errno = 0 ∧
    Step.Completed dir mid (Step.replace "journal" p.bytes) journal last ∧
    Step.Replacement.Installed dir "journal" p.bytes journal last ∧ final.errno = 0

def Acknowledged (c : Command) (dir : UInt32) (v : View) (objects reads ops t : Trace)
    (p : Proposal) (check : Meaning) :=
  Receipt dir p reads ops t ∧
  ∀ (image : Trace → Probe.Files) (before : Trace),
    let prior := image (before ++ reads)
    let final := image (before ++ reads ++ ops)
    (∀ s, advance image before s (.published reads ops p true) = settled (p.bytes,final)) ∧
    (Probe.Stable dir prior reads → Visibility.Honors image dir (before ++ reads)
      (Renames.ordered p.batch) ops → BoundedObjects final → Closed prior (v.rows.map Prod.fst) →
      check prior final p ∧ Future final p ∧
      (Reads c dir objects prior → Retained final p.bytes p.row.name p.row.expected p.row.next))

theorem acknowledged {bytes phase} (load : Input c dir replay v objects)
    (effect : Effect dir v front a seed name id t (some (.ok bytes)) check phase) :
    ∃ reads ops p, phase = .published reads ops p true ∧ bytes = idLine p.row.next ∧
      Attempt dir v front a seed name id reads p ∧ Acknowledged c dir v objects reads ops t p check := by
  cases effect with
  | idle bad => obtain ⟨⟨_,h⟩,_⟩ := bad; contradiction
  | halted bad =>
    rcases bad with h | ⟨_,h⟩ <;> cases h
  | @published p reads ops first journal tail mid last tried eq files ok done installed response post =>
    rcases response with ⟨h,_⟩ | ⟨final,rfl,h | result⟩
    · contradiction
    · contradiction
    rw [Recording.report] at result
    split at result
    · next accepted =>
      cases result
      refine ⟨reads,ops,p,by simp [Recording.confirmed,accepted],rfl,tried,
        ⟨_,_,_,_,_,eq,files,ok,done,installed,eq_of_beq accepted⟩,fun image before =>
        ⟨fun _ => rfl,?_⟩⟩
      intro stable host limit closed
      obtain ⟨rfl,_,_,_,_,_,_,written⟩ := tried
      obtain ⟨placed,_,meaning⟩ := post image (before ++ reads) stable host limit
      exact ⟨meaning closed,future written.2.1 placed closed,
        fun prior => retained written.2.1 placed closed (grounded load prior)⟩
    · cases result

def Durable (c : Command) (name id path : String) (t : Trace) :=
  ∃ data dir setup replay objects work v front a seed reads ops, ∃ (p : Proposal) (closed out : Reply),
    let receipt := idLine p.row.next
    let meaning := Tx.Consequence v a seed data c
    t = setup ++ replay ++ work ++ [(⟨.close,dir,[]⟩,closed),(⟨.write,1,receipt⟩,out)] ∧
    Tx.Attached c path data dir setup ∧ Source c dir replay v front a seed ∧
    Input c dir replay v objects ∧ Script.Runs (transact dir (c.plan data)) (replay ++ work) (.ok receipt) ∧
    Script.Runs (transact dir (Tx.dispatch c data v)) work (.ok receipt) ∧
    Effect dir v front a seed name id work (some (.ok receipt)) meaning (.published reads ops p true) ∧
    Attempt dir v front a seed name id reads p ∧ Acknowledged c dir v objects reads ops work p meaning ∧
    Reply.errno out = 0 ∧ Writing.Sent 1 receipt out

theorem cli_durable {args path} (w : Writing.Writer c name id)
    (which : route args = some (path,c.words)) (ok : Script.Runs (choose args) t 0) :
    Durable c name id path t := by
  obtain ⟨_,_,_,rfl,done,sent⟩ := cli_write w which ok
  obtain ⟨bytes,out,rfl,good,rfl⟩ := sent.zero
  rcases done with ⟨_,early⟩ | ⟨data,dir,setup,under,closed,rfl,attached,run,locked⟩
  · rcases early with ⟨_,bad,_⟩ | ⟨_,_,_,_,_,_,bad,_⟩ <;> contradiction
  rcases locked with ⟨_,_,bad,_⟩ | ⟨replay,work,v,front,a,seed,rfl,source,called,showing⟩
  · contradiction
  obtain ⟨objects,load⟩ := input source
  obtain ⟨phase,effect⟩ := classify showing
  obtain ⟨reads,ops,p,rfl,rfl,tried,ack⟩ := acknowledged load effect
  exact ⟨data,dir,setup,replay,objects,work,v,front,a,seed,reads,ops,p,closed,out,
    by simp [List.append_assoc],attached,source,load,run,called,effect,tried,ack,good,Writing.sent _ _ _⟩

end Tig.Power
