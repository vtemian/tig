import Delivery

namespace Tig

def asAnswer : Result Bytes → Result Plan
  | .ok bytes => .ok (.answer bytes)
  | .error msg => .error msg

-- The CLI may fail at attachment or during a read. Once the actual probe
-- reads stably, pin the delivered stdout/stderr request and exit status.
-- No assumption of successful stdout, stderr or a successful lookup.
def Reports (f : Probe.Files) (c : Command) (expected : Result Bytes) :=
  ∀ args path t code, route args = some (path,c.words) → Script.Runs (choose args) t code →
    (∃ operations msg out, t = operations ++ out ∧ AccessError msg ∧
      Script.Runs (repository path c.create (fun _ => c.plan [])) operations (.error msg) ∧
      Delivered (.error msg) out code) ∨
    ∃ dir opening lock parent before rest closed out action answer,
      OpenedDir path c.create dir opening ∧ Reply.errno lock = 0 ∧
      (if c.create then Script.Runs (syncParent dir) parent true else parent = []) ∧
      t = (opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ before ++ rest ++
        [(⟨.close,dir,[]⟩,closed)]) ++ out ∧
      Script.Runs ((c.plan []).run dir) before action ∧
      Script.Runs (finish dir action) rest answer ∧ Delivered answer out code ∧
      (Probe.Reads dir f before → rest = [] ∧ answer = expected ∧ Delivered expected out code)

private theorem answer_finished {dir action rest answer expected}
    (eq : action = asAnswer expected) (run : Finished dir action rest answer) :
    rest = [] ∧ answer = expected := by
  subst action
  cases expected <;> cases run <;> exact ⟨rfl,rfl⟩

theorem command_reports {f c expected} (names : Probe.Names f)
    (noInput : Command.consumes c = false)
    (pureResult : Probe.inspect f (c.plan []) = asAnswer expected) :
    Reports f c expected := by
  intro args path t code selected run
  obtain ⟨before,out,answer,rfl,db,reported⟩ := Command.finished selected run
  cases db with
  | stdin takes => simp [noInput] at takes
  | attach input call early =>
    simp [Command.Input,noInput] at input
    obtain ⟨rfl,rfl⟩ := input
    exact .inl ⟨_,_,_,rfl,early.reason,call,reported⟩
  | locked input _ opened lock sync probe _ finish done =>
    simp [Command.Input,noInput] at input
    obtain ⟨rfl,rfl⟩ := input
    refine .inr ⟨_,_,_,_,_,_,_,_,_,_,opened,lock,sync,rfl,probe,finish,reported,?_⟩
    intro stable
    have result := (Probe.reads_refine _ names probe stable).symm.trans pureResult
    obtain ⟨rfl,rfl⟩ := answer_finished result done
    exact ⟨rfl,rfl,reported⟩

theorem reports_cat {f w id path data} (names : Probe.Names f)
    (opened : Probe.inspect f openView = .ok w)
    (read : Probe.inspect f (w.cat id path) = expectedRead data) :
    Reports f (.cat id path) (expectedRead data) := by
  apply command_reports names rfl
  change Probe.inspect f (catPlan id path) = _
  rw [catPlan,Probe.inspect_bind,opened]
  change Probe.inspect f (w.cat id path >>= _) = _
  rw [Probe.inspect_bind,read]
  cases data <;> rfl

theorem reports_recover {f v} (names : Probe.Names f)
    (opened : Probe.inspect f openView = .ok v) (closed : ClosedLog f v.log) :
    Reports f .recover (.ok (jsonObject v.refs)) := by
  apply command_reports names rfl
  exact recover_iff.mpr ⟨v,open_iff.mp opened,closed,rfl⟩

def tipReply (v : View) (name : String) : Result Bytes :=
  match head name v.log with
  | some id => .ok (idLine id)
  | none => .error "unknown ref"

def logReply (v : View) (name : String) : Result Bytes :=
  match head name v.log with
  | some _ => .ok (jsonArray ((v.rows.filter (fun x => x.1.name == name)).map (fun x => x.1.next)))
  | none => .error "unknown ref"

private theorem open_query {f v} {k : View → Probe Plan} {result}
    (opened : Probe.inspect f openView = .ok v)
    (tail : Probe.inspect f (k v) = result) :
    Probe.inspect f (openView >>= k) = result := by
  rw [Probe.inspect_bind,opened]
  exact tail

theorem reports_refs {f v} (names : Probe.Names f)
    (opened : Probe.inspect f openView = .ok v) (name : String) :
    Reports f (.head name) (tipReply v name) ∧ Reports f (.log name) (logReply v name) := by
  constructor
  · apply command_reports names rfl
    apply open_query opened
    simp only [View.current,tipReply]
    cases head name v.log <;> rfl
  · apply command_reports names rfl
    apply open_query opened
    simp only [View.history,View.current,logReply]
    cases head name v.log <;> rfl

theorem reports_list {f v id entries} (names : Probe.Names f)
    (opened : Probe.inspect f openView = .ok v)
    (list : Probe.inspect f (v.entries id) = .ok entries) :
    Reports f (.list id) (.ok (jsonObject entries)) := by
  apply command_reports names rfl
  apply open_query opened
  apply Probe.chain
  · apply Probe.chain list
    rfl
  · rfl

theorem reports_unpublished {f v id} (names : Probe.Names f)
    (opened : Probe.inspect f openView = .ok v) (absent : seen v.log id = false) :
    Reports f (.list id) (.error "unpublished snapshot") ∧
      ∀ path, Reports f (.cat id path) (.error "unpublished snapshot") := by
  constructor
  · apply command_reports names rfl
    apply open_query opened
    simp only [View.entries,published_only v id absent]
    rfl
  · intro path
    apply command_reports names rfl
    apply open_query opened
    simp only [View.cat,published_only v id absent]
    rfl

private theorem all_blobs {f} {items : Entries}
    (good : ∀ p ∈ items, BlobBacked f p.2) :
    Probe.inspect f (checkBlobs [] items) = .ok () := by
  induction items with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨_,stored⟩ := good pair (.head _)
    apply Probe.chain
    · apply Probe.chain (readable_blob stored)
      rfl
    · exact ih fun p mem => good p (.tail _ mem)

attribute [local instance] probeLaws

private def inspectBucket (edge : String × String) : Probe Entries := do
  let items ← child [] edge.1 edge.2
  checkBlobs [] items
  return items

private theorem list_all {f} {tree : Entries} (good : ∀ e ∈ tree, BucketBacked f e) :
    ∃ groups, Probe.inspect f (tree.mapM inspectBucket) = .ok groups := by
  induction tree with
  | nil => exact ⟨[],rfl⟩
  | cons edge more ih =>
    obtain ⟨groups,tail⟩ := ih fun e mem => good e (.tail _ mem)
    obtain ⟨items,stored,decode,_,all⟩ := good edge (.head _)
    have one : Probe.inspect f (inspectBucket edge) = .ok items := by
      apply Probe.chain
      · apply Probe.chain (readable_object stored)
        exact (Probe.inspect_lift _ _).trans decode
      · apply Probe.chain (all_blobs (fun p mem => (all p mem).2))
        rfl
    refine ⟨items::groups,?_⟩
    rw [List.mapM_cons]
    apply Probe.chain one
    apply Probe.chain tail
    rfl

theorem reports_complete_list {f v id} (names : Probe.Names f)
    (opened : Probe.inspect f openView = .ok v) (closed : ClosedLog f v.log)
    (pub : seen v.log id = true) :
    ∃ entries, Probe.inspect f (v.entries id) = .ok entries ∧
      Reports f (.list id) (.ok (jsonObject entries)) := by
  obtain ⟨s,auth,edges⟩ := closed.published pub
  obtain ⟨groups,all⟩ := list_all edges
  have root : Probe.inspect f (v.root id) = .ok s := by
    simpa [View.root,pub] using readable_root auth
  have answer : Probe.inspect f (v.entries id) = .ok (sortedByKey groups.flatten) := by
    apply Probe.chain root
    apply Probe.chain all
    rfl
  exact ⟨_,answer,reports_list names opened answer⟩

end Tig
