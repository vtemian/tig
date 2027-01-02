import WriterEffects
import ReadSuccess

namespace Tig.Tx
open Numbered

variable {dir : UInt32} {v : View} {name id other : String} {g : Option String}
  {t replay : Trace} {p : Proposal} {answer : Answer} {f final : Probe.Files}
  {front : Bytes} {a : Dictionary} {seed : a.Seeded}

def Readback (f : Probe.Files) (id q : String) (value : Option Bytes) :=
  Contents.readFile f id q = some value ∧
  (∀ args path t, route args = some (path,Command.words (.cat id q)) →
    Script.Runs (choose args) t 0 → ∃ dir v work bytes, Existing.Read path id q t dir v work bytes ∧
      ∀ later, Extends f later → Probe.Stable dir later work → value = some bytes) ∧
  ∀ later, Extends f later → Contents.readFile later id q = some value

theorem readback {q value} (tree : TreeBacked f id)
    (read : Contents.readFile f id q = some value) : Readback f id q value := by
  obtain ⟨prior,hit,rest⟩ := Existing.readback tree q
  cases Option.some.inj (hit.symm.trans read)
  exact ⟨hit,rest⟩

def VisiblePatch (id : String) (parse : Unit → Result Patch) : Meaning := fun f final p =>
  GraphEdit.Pair final p.row.next id "" ∧ ∃ edits, parse () = .ok edits ∧
    ∀ q, ∃ prior, Contents.readFile f id q = some prior ∧
      Readback final p.row.next q (Payloads.update q prior edits)

theorem visible_patch {parse} (facts : PatchFacts dir id parse f final p) :
    VisiblePatch id parse f final p := by
  obtain ⟨edits,_,b,parsed,_,⟨xs,rfl,series,same,_⟩,_,stable,saved,grow,_,root,tree,edit,pair⟩ := facts
  have objects := Payloads.staged series stable (Fresh.empty _) saved
    (rest := []) (by simp [Payloads.Saved])
  rw [same,List.append_nil] at objects
  refine ⟨pair,edits,parsed,?_⟩
  intro q
  obtain ⟨prior,old,hit⟩ := Payloads.result (patch := edits) rfl root grow objects edit q
  exact ⟨prior,old,readback tree hit⟩

def VisibleMerge (v : View) (a : Dictionary) (seed : a.Seeded)
    (id other : String) (g : Option String) : Meaning := fun _ final p =>
  GraphEdit.Pair final p.row.next id other ∧ (g = none ∨ g = some p.row.next) ∧
  ∃ base, MergeSource.Selected a (MergeDecision.events v) (Ancestry.numbered (a.index seed) v)
    id other base ∧ MergeImages.Outcome final base id other p.row.next ∧
    ∀ q, ∃ old left right result, Readback final base q old ∧ Readback final id q left ∧
      Readback final other q right ∧ Readback final p.row.next q result ∧
      MergeImages.Merged old left right result

private theorem retained {key} (closed : Continuity.Closed f (v.rows.map Prod.fst))
    (grow : Extends f final) (hit : WireIndex.Listed (utf8 key) (MergeDecision.events v)) :
    TreeBacked final key := by
  have seen : BranchDecision.live v key := by
    simpa [BranchDecision.live,Existing.events,MergeDecision.events,WireFrame.written,List.map_reverse]
      using hit
  exact grow.tree (((Continuity.closed_iff _ _).mp closed).published (BranchDecision.seen_live seen))

theorem visible_merge (prior : p.prior = v)
    (facts : MergeFacts dir v a seed id other g f final p) :
    VisibleMerge v a seed id other g f final p := by
  obtain ⟨_,_,_,⟨base,_,_,_,_,_,_,chosen,rfl,old,ours,theirs,plan,_⟩,
    agreed,stable,_,grow,closed,_,tree,edit,pair⟩ := facts
  have outcome := MergeImages.installed old ours theirs plan stable grow edit
  refine ⟨pair,agreed,base,chosen,outcome,?_⟩
  obtain ⟨_,_,_,x,y,z,_⟩ := chosen
  rw [prior] at closed
  have b := retained closed grow z.2.2
  have l := retained closed grow x.2.2
  have r := retained closed grow y.2.2
  intro q
  obtain ⟨_,_,_,_,u,w,h,k,joined⟩ := MergeImages.complete outcome b l r tree q
  exact ⟨_,_,_,_,readback b u,readback l w,readback r h,readback tree k,joined⟩

def Consequence (v : View) (a : Dictionary) (seed : a.Seeded) (data : Bytes) :
    Command → Meaning
  | .init => Initial
  | .branch _ key => fun _ _ p => p.row.next = key
  | .edit cmd _ expected => VisiblePatch expected (fun _ => cmd.parse data)
  | .merge _ expected incoming guard => VisibleMerge v a seed expected incoming guard
  | _ => fun _ _ _ => False

theorem conclude {check goal : Meaning} (h : Showing dir v front a seed name id t answer check)
    (imply : ∀ {f final} {p : Proposal}, p.prior = v → check f final p → goal f final p) :
    Showing dir v front a seed name id t answer goal := by
  rcases h with read | ⟨l,r,u,p,eq,prior,ref,expected,stage,written,last⟩
  · exact .inl read
  refine .inr ⟨l,r,u,p,eq,prior,ref,expected,stage,written,?_⟩
  rcases last with stopped | ⟨ops,vis,post⟩
  · exact .inl stopped
  refine .inr ⟨ops,vis,?_⟩
  intro disk before stable host limit
  obtain ⟨placed,auth,facts⟩ := post disk before stable host limit
  exact ⟨placed,auth,fun closed => imply prior (facts closed)⟩

-- The older history is fixed by the journal and the exact cache calls,
-- with an independent file map allowed for every compatible replay.
def Source (c : Command) (dir : UInt32) (t : Trace) (v : View) (front : Bytes)
    (a : Dictionary) (seed : a.Seeded) :=
  Prefix v front a seed ∧
  if c.create then t = [] ∧ v = .blank ∧ front = magic
  else WireCache.Loaded dir t v ∧ MergeDecision.Source dir t v a seed ∧
    ∃ left right raw, t = left ++ right ∧
      Script.Runs ((Probe.get "journal").run dir) left (.ok (some raw)) ∧
      readLog raw = .ok (v.rows.map Prod.fst) ∧ Probe.Walk dir right ∧
      (∀ disk, Probe.Stable dir disk right → Correspondence.Admits disk (MergeDecision.events v))

theorem opened {c : Command} (no : c.create = false) (loaded : WireCache.Loaded dir replay v) :
    ∃ (front : Bytes) (a : Dictionary) (seed : a.Seeded), Source c dir replay v front a seed := by
  have copy := loaded
  obtain ⟨l,r,raw,eq,file,read,walk,_,a,seed,all,opened,table,ids,cache,replayed⟩ := copy
  refine ⟨_,a,seed,⟨all,opened⟩,?_⟩
  rw [if_neg (by simp [no])]
  refine ⟨loaded,⟨all,l,r,table,ids,eq,cache,replayed⟩,l,r,raw,eq,file,read,walk,?_⟩
  intro disk stable
  have fields := Correspondence.complete replayed.fields
  exact Correspondence.admits seed (by simpa only [MergeDecision.events,List.reverse_reverse] using fields)
    (WireCache.backed cache stable) opened.passed

def dispatch (c : Command) (data : Bytes) (v : View) : Probe Plan :=
  if c.create then c.plan data else Existing.after c data v

theorem dispatched {c data} (writer : Writing.Writer c name id)
    (origin : Source c dir replay v front a seed)
    (h : Call (transact dir (dispatch c data v)) t answer) :
    Showing dir v front a seed name id t answer (Consequence v a seed data c) := by
  obtain ⟨old,source⟩ := origin
  cases writer with
  | init =>
    obtain ⟨_,rfl,rfl⟩ := (show replay = [] ∧ v = .blank ∧ front = magic from source)
    exact initialized seed h
  | branch =>
    simp only [Command.create,Bool.false_eq_true,if_false] at source
    exact branch old source.1 h
  | edit => exact conclude (patched old h) (fun _ facts => visible_patch facts)
  | merge =>
    simp only [Command.create,Bool.false_eq_true,if_false] at source
    exact conclude (merged old source.2.1 h) visible_merge

end Tig.Tx
