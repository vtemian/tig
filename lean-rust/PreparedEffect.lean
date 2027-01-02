import InterruptedInstall
import BranchReplay
import GraphEdit

namespace Tig.Tx
open Numbered Publication Continuity

abbrev Meaning := Probe.Files → Probe.Files → Proposal → Prop

variable {dir : UInt32} {v : View} {row : Row} {g : Option String} {p : Proposal}
  {t before ops review : Trace} {pending b : Batch} {check : Meaning}

def Tip (v : View) (row : Row) :=
  WireIndex.lastID (utf8 row.name) [] (WireFrame.written (v.rows.map Prod.fst)).reverse =
    utf8 row.expected

def Post (f final : Probe.Files) (p : Proposal) (check : Meaning) :=
  Installed f final p ∧ Authenticated final p.row.next p.target ∧
  (Closed f (p.prior.rows.map Prod.fst) → check f final p)

def Prepared (dir : UInt32) (v : View) (row : Row) (g : Option String)
    (t : Trace) (pending : Batch) (check : Meaning) :=
  Probe.Stage dir t [] pending ∧
  ∀ {review p ops last}, Approved dir v pending row g review p →
    Step.Completed dir 0 (objectSteps pending) ops last → Tip v row →
      ∀ f, Probe.Stable dir f (t ++ review) → BoundedObjects (Renames.image f ops) →
        Post f (Renames.image f ops) p check

-- The image is supplied only after fixing the publication and exact
-- object segment. Stability only constrains reads exercised by the plan.
theorem Prepared.shows {last} (made : Prepared dir v row g t pending check)
    (yes : Approved dir v pending row g review p)
    (done : Step.Completed dir 0 (objectSteps pending) ops last) (tip : Tip v row)
    (disk : Trace → Probe.Files) (pre : Trace)
    (stable : Probe.Stable dir (disk pre) (t ++ review))
    (host : Visibility.Honors disk dir pre (Renames.ordered pending) ops)
    (limit : BoundedObjects (disk (pre ++ ops))) :
    Post (disk pre) (disk (pre ++ ops)) p check := by
  have early := (stable.split made.1.1 yes.2.2.2.2.1.2.1.walk).1
  have fresh := (made.1.2 _ early (Fresh.empty _)).1
  have perm : (Renames.ordered pending).Perm pending := List.mergeSort_perm _ _
  have actual := (host.exact_image ((perm.symm.map Prod.fst).nodup fresh.unique)).trans
    ((Renames.permute perm fresh.unique _).trans (Renames.installed_objects fresh done).1.symm)
  rw [actual] at limit ⊢
  exact made.2 yes done tip _ stable limit

theorem branching {name id}
    (published : ∀ {r p}, Approved dir v [] (BranchDecision.row name id) none r p →
      seen v.log id = true) :
    Prepared dir v (BranchDecision.row name id) none [] [] (fun _ _ p => p.row.next = id) := by
  have stage : Probe.Stage dir [] [] [] := .unchanged .still
  refine ⟨stage,?_⟩
  intro r p ops last yes done _ f stable _
  have live := published yes
  obtain ⟨prior,_,cmd,_,⟨_,target,_⟩,_⟩ := yes
  obtain ⟨keep,_,auth⟩ := Probe.stored stage target done f stable
  have key : p.row.next = id := congrArg Row.next cmd
  rw [← cmd] at auth
  refine ⟨⟨keep,auth.1,?_⟩,auth,fun _ => key⟩
  intro old
  rw [prior] at old ⊢
  apply Scan.append (old.grow keep)
  rw [key]
  exact keep.tree (((closed_iff _ _).mp old).published live)

theorem from_open {name id} (old : WireCache.Loaded dir before v) :
    Prepared dir v (BranchDecision.row name id) none [] [] (fun _ _ p => p.row.next = id) := by
  apply branching
  intro _ _ yes
  have how := (BranchDecision.exact_code old yes.2.2.2.2.1).symm.trans yes.2.2.2.2.2
  unfold BranchDecision.result at how
  split at how
  · split at how
    · next hit => exact BranchDecision.seen_live hit
    · contradiction
  · contradiction

def Initial : Meaning := fun _ final p =>
  Authenticated final p.row.next {} ∧ GraphEdit.Pair final p.row.next "" ""

theorem creating (staged : GenesisOrder.Staged dir t pending) :
    Prepared dir .blank GenesisOrder.row none t pending Initial := by
  have stage := Probe.propose staged
  refine ⟨stage.1,?_⟩
  intro r p ops last yes done _ f stable _
  obtain ⟨prior,_,cmd,_,⟨_,target,_⟩,_⟩ := yes
  obtain ⟨stored,eq⟩ := Probe.submitted stage target done
  obtain ⟨keep,_,auth⟩ := stored f stable
  have key : p.row.next = address (snapshot {}) := congrArg Row.next cmd
  have raw : snapshot p.target = snapshot {} := eq f stable
  change Authenticated (Renames.image f ops) GenesisOrder.row.next p.target at auth
  rw [← cmd] at auth
  have hit := auth.1
  rw [raw] at hit
  have blank : Authenticated (Renames.image f ops) p.row.next {} :=
    ⟨hit,key.symm,WireFrame.genesis_decoded⟩
  refine ⟨⟨keep,auth.1,?_⟩,auth,fun _ => ⟨blank,[],blank⟩⟩
  intro _
  rw [prior]
  exact Scan.initialized _ key hit

variable {name id other key : String} {changes : Changes}

theorem attach (built : Planning.Candidate dir v id other b changes t pending key)
    (yes : Approved dir v pending ⟨name,id,key⟩ g review p) :
    Probe.Built dir v id other b changes (t ++ review) p := by
  obtain ⟨root,l,cache,i,dirty,s,tree,more,c,x,rfl,got,reads,rebuilt,saved,checks,_,ran⟩ := built
  cases got with
  | read live loaded =>
    refine ⟨root,l,cache,i,dirty,s,tree,more,c,x,review,live,by simp [List.append_assoc],
      loaded,reads,rebuilt,saved,checks,?_⟩
    rw [yes.2.1,yes.2.2.1]
    exact ⟨ran,yes.2.2.2.2.1.2.1⟩

def EditFacts (dir : UInt32) (before : Trace) (b : Batch) (id other : String)
    (g : Option String) (changes : Changes) : Meaning := fun f final p =>
  (g = none ∨ g = some p.row.next) ∧ Probe.Stable dir f before ∧
  Extends (overlay f b) final ∧ Extends f final ∧ Closed f (p.prior.rows.map Prod.fst) ∧
  TreeBacked f id ∧ TreeBacked final p.row.next ∧ Payloads.Edits f final id changes p.row.next ∧
  GraphEdit.Pair final p.row.next id other

theorem built (valid : hexWord 64 id = true) (stage : Probe.Stage dir before [] b)
    (tree : Planning.Candidate dir v id other b changes t pending key)
    (agreed : g = none ∨ g = some key) :
    Prepared dir v ⟨name,id,key⟩ g (before ++ t) pending (EditFacts dir before b id other g changes) := by
  obtain ⟨_,candidate⟩ := tree.produced
  have all := stage.prepare candidate
  refine ⟨all.1,?_⟩
  intro r p ops last yes done tip f stable limit
  have assembled := attach tree yes
  have target := yes.2.2.2.2.1.2.1
  obtain ⟨keep,same,auth⟩ := Probe.stored all.1 target done f stable
  have cmd := yes.2.2.1
  have prior := yes.1
  rw [← cmd] at auth
  rw [List.append_assoc] at stable
  have written := done
  rw [← yes.2.1] at written
  have facts (closed : Closed f (p.prior.rows.map Prod.fst)) :=
    GraphEdit.installed valid (name := utf8 name) (rows := v.rows.map Prod.fst) tip
      stage assembled written stable limit (by rw [prior] at closed; exact closed)
  refine ⟨⟨keep,auth.1,?_⟩,auth,?_⟩
  · intro old; rw [prior]; exact (facts old).1
  intro old
  have closed := old
  rw [prior] at closed
  obtain ⟨final,edit,pair⟩ := facts old
  have endWalk := candidate.1.1.join target.walk
  have early := (stable.split stage.1 endWalk).1
  have fresh := (stage.2 f early (Fresh.empty _)).1
  have part := (stable.split stage.1 endWalk).2
  have extension := (candidate.1.2 f (part.split candidate.1.1 target.walk).1 fresh).2
  rw [← same] at extension
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,live,_⟩ := assembled
  exact ⟨by rw [cmd]; exact agreed,early,extension,keep,old,
    ((closed_iff _ _).mp closed).published live,final _ (by simp),edit,pair⟩

end Tig.Tx
