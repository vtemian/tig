import BranchReceipt

namespace Tig.Tx
open Numbered WireFrame Continuity GenesisOrder

variable {dir : UInt32} {ops before review : Trace} {p : Proposal}
  {a b : Dictionary} {seed : a.Seeded} {sb : b.Seeded}
  {path : String} {args : List String} {t : Trace}

def genesisTrial (before : Trace) (p : Proposal) : Trial :=
  ⟨[],raw,address raw,before,p.batch⟩

abbrev FirstApproval (dir : UInt32) (a : Dictionary) (seed : a.Seeded) (before review : Trace)
    (p : Proposal) (b : Dictionary) (sb : b.Seeded) :=
  Fixed dir magic a seed (before ++ review) review p [genesisTrial before p] [Grant.tip {}] b sb

def CreatedAt (dir : UInt32) (before review ops : Trace) (p : Proposal)
    (b : Dictionary) (sb : b.Seeded) :=
  ∀ (image : Trace → Probe.Files) (pre : Trace), Probe.Stable dir (image pre) (before ++ review) →
    Visibility.Honors image dir pre (Renames.ordered p.batch) ops →
    let f := image pre
    let g := image (pre ++ ops)
    let c := b.codec g
    let i := b.code (address raw)
    let db := Graph.write c Layers.empty i i
    Installed f g p ∧ Closed g [row] ∧ Layers.Backed (b.available g) db ∧
    AppliedAt c b.sealOf Layers.empty [] db (Permit.entry (b.index sb) p)
      (token (b.index sb) p.guardID) [Permit.ofTrial b (genesisTrial before p) (Grant.tip {})]

-- Even if interrupted initialization left files behind, the model starts
-- from the empty index and applies the single proposed object to it.
theorem created_at (fixed : FirstApproval dir a seed before review p b sb)
    (ran : GenesisOrder.Staged dir before p.batch) (yes : Publication.Approved dir .blank p.batch row none review p)
    (saved : SubmittedAt dir (before ++ review) ops p raw) : CreatedAt dir before review ops p b sb := by
  intro image pre stable host
  have prior := yes.1
  have cmd := yes.2.2.1
  have key : p.row.next = address raw := congrArg Row.next cmd
  obtain ⟨keep,placed,auth⟩ := saved.1 image pre stable host
  have bytes := auth.1
  rw [saved.2 _ stable,cmd] at bytes
  have closed := Scan.initialized row rfl bytes
  refine ⟨⟨keep,auth.1,fun _ => by rw [prior,cmd]; exact closed⟩,closed,?_⟩
  have staged : Trial.Ran dir (genesisTrial before p) := ran
  have first := (stable.split (Probe.propose staged).1.1 yes.2.2.2.2.1.2.1.walk).1
  have grow : Extends (overlay (image pre) p.batch) (image (pre ++ ops)) := by
    rw [placed]; exact .refl _
  have layout : Grant.Matches b (image (pre ++ ops)) Layers.empty (Grant.tip {}) :=
    Grant.matches_tip genesis_decoded (by simp) (by simp)
  obtain ⟨hit,backed,made,_⟩ := Grant.staged staged (fixed.names _ (.head _))
    (first.reservation staged) (Fresh.empty _) grow (Layers.blank _ (b.codec (image (pre ++ ops)))).1
    .done rfl layout
  have old : Disk.Consistent (b.codec (image (pre ++ ops))) b.sealOf
      ⟨Layers.empty,entries (a.index seed) p.prior.rows.reverse,
        cursor (entries (a.index seed) p.prior.rows.reverse)⟩ := by
    rw [prior]
    exact Disk.start _ _
  have present : Grant.Present b (Grant.next b (image (pre ++ ops)) Layers.empty (address raw))
      p.row.next := by rw [key]; exact hit
  have applied := fixed.apply_at (space := b) (fun _ _ h => h) auth old made present
  rw [prior] at applied
  exact ⟨Grant.backing grow backed,applied⟩

theorem cli_init (which : route args = some (path,["init"])) (run : Script.Runs (choose args) t 0) :
    ∃ dir setup before review ops rest p, ∃ (b : Dictionary) (sb : b.Seeded),
      t = setup ++ (before ++ review) ++ rest ∧ Attached .init path [] dir setup ∧
      GenesisOrder.Staged dir before p.batch ∧
      (∃ bytes, Probe.Probed dir p.batch (address raw) review (.ok (some bytes)) ∧
        address bytes = address raw ∧ readSnapshot bytes = .ok {}) ∧
      Publication.Approved dir .blank p.batch row none review p ∧
      FirstApproval dir Dictionary.initial Dictionary.initial_seeded before review p b sb ∧
      Grant.keys [Permit.ofTrial b (genesisTrial before p) (Grant.tip {})] =
        [b.lookup (utf8 (address raw))] ∧
      SubmittedAt dir (before ++ review) ops p raw ∧ CreatedAt dir before review ops p b sb ∧
      Receipt dir p ops rest := by
  obtain ⟨valid,data,input,dir,opening,lock,parent,work,rest,closed,action,bytes,out,stdin,opened,
    held,sync,rfl,good,plan,last⟩ := Command.completed (c := .init) which run
  have blank : data = [] := stdin.1
  subst data
  obtain ⟨result,probed,eq⟩ := Writing.planned (writer := Tig.init) plan
  cases result with
  | error => contradiction
  | ok p =>
    cases eq
    obtain ⟨ops,sent⟩ := receipt (closed := closed) good last
    obtain ⟨_,done⟩ := sent.objects
    rcases GenesisOrder.prepared probed with ⟨_,bad,_⟩ | ⟨pending,before,review,rfl,ran,approved⟩
    · contradiction
    have yes := Publication.approved approved
    have batch := yes.2.1
    subst pending
    have key : p.row.next = address raw := congrArg Row.next yes.2.2.1
    have steps : Trial.Series dir [] [genesisTrial before p] p.batch := .cons ran (.nil _)
    have calls : ([genesisTrial before p].flatMap Trial.calls).Sublist (before ++ review) := by
      simp [genesisTrial]
    have layouts : ∀ m ∈ [Grant.tip {}], m.Valid p.row.next := by
      intro m h
      rw [List.mem_singleton] at h
      subst m
      exact ⟨rfl,rfl,fun _ => key.symm⟩
    obtain ⟨b,sb,fixed⟩ := fixed_approval (initial Dictionary.initial_seeded) yes rfl
      steps calls rfl layouts
    have rows : entries (Dictionary.initial.index Dictionary.initial_seeded) p.prior.rows.reverse = [] := by
      rw [yes.1]; rfl
    have seq := fixed.review.2.2.2.1
    have permit := fixed.permit
    rw [rows] at seq permit
    have read := genesis_read sb fixed.review.1 seq permit
    rw [key] at read
    have built : Probe.Produced dir before [] p.batch p.row.next raw := by
      rw [key]; exact Probe.propose (x := genesisTrial before p) ran
    have target : Probe.Decoded dir p.batch p.row.next readSnapshot review (.ok p.target) := by
      rw [key]; exact yes.2.2.2.2.1.2.1
    have saved := submitted_at built target done
    let setup := input ++ opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent
    let final := rest ++ [(⟨.close,dir,[]⟩,closed),(⟨.write,1,bytes⟩,out)]
    exact ⟨dir,setup,before,review,ops,final,p,b,sb,by simp [setup,final,List.append_assoc],
      ⟨input,opening,lock,parent,stdin,valid,opened,held,sync,rfl⟩,ran,read,yes,fixed,fixed.keys,
      saved,created_at fixed ran yes saved,sent⟩

end Tig.Tx
