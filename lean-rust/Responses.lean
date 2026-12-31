import Commands

namespace Tig

-- Every accepted query starts from this same freshly authenticated view.
-- No global graph health hypothesis is needed to justify a successful read.
inductive Answered (f : Probe.Files) (v : View) : Command → Bytes → Prop where
  | head {ref id} : head ref v.log = some id → Answered f v (.head ref) (idLine id)
  | log {ref id} : head ref v.log = some id →
    Answered f v (.log ref) (jsonArray ((v.rows.filter (fun x => x.1.name == ref)).map (fun x => x.1.next)))
  | recover : ClosedLog f v.log → Answered f v .recover (jsonObject v.refs)
  | list {id entries} : seen v.log id = true → Probe.inspect f (v.entries id) = .ok entries →
    Answered f v (.list id) (jsonObject entries)
  | cat {id path data} : seen v.log id = true →
    (∃ s b items key, Authenticated f id s ∧ s.tree.lookup (slot path) = some b ∧
      f b = some (bucket items) ∧ address (bucket items) = b ∧
      items.lookup path = some key ∧ f key = some (tagged "blob" data) ∧
      address (tagged "blob" data) = key) →
    Answered f v (.cat id path) data

-- For writers the witness retains the command, bytes, prestate and actual
-- proposal. The caller does not get to pick an independent successful plan.
inductive Prepared (f : Probe.Files) (data : Bytes) (p : Proposal) : Command → View → Prop where
  | init : Probe.inspect f Tig.init = .ok p → Prepared f data p .init .blank
  | branch {v name id} : OnDisk f v → Probe.inspect f (fork v name id) = .ok p →
    Prepared f data p (.branch name id) v
  | edit {v cmd name id} : OnDisk f v →
    Probe.inspect f (View.patch v name id (fun _ => EditCommand.parse cmd data)) = .ok p →
    Prepared f data p (.edit cmd name id) v
  | merge {v name id other guard} : OnDisk f v →
    Probe.inspect f (View.mergeInto v name id other guard) = .ok p →
    Prepared f data p (.merge name id other guard) v

def Produced (f : Probe.Files) (c : Command) (data : Bytes) : Plan → Prop
  | .answer bytes => ∃ v, OnDisk f v ∧ Answered f v c bytes
  | .publish p => ∃ v, Prepared f data p c v

private theorem current_head {f v ref id}
    (h : Probe.inspect f (View.current v ref) = .ok id) : head ref v.log = some id := by
  unfold View.current at h
  split at h
  · contradiction
  · next found => cases h; exact found

theorem Command.produced {f c data action}
    (ok : Probe.inspect f (Command.plan c data) = .ok action) : Produced f c data action := by
  cases c with
  | init =>
    obtain ⟨_,built,h⟩ := Probe.sequence ok
    cases h
    exact ⟨_,.init built⟩
  | head ref =>
    obtain ⟨v,read,h⟩ := Probe.sequence ok
    obtain ⟨_,body,done⟩ := Probe.sequence h
    obtain ⟨_,id,out⟩ := Probe.sequence body
    cases out; cases done
    exact ⟨v,open_iff.mp read,.head (current_head id)⟩
  | log ref =>
    obtain ⟨v,read,h⟩ := Probe.sequence ok
    obtain ⟨_,history,done⟩ := Probe.sequence h
    obtain ⟨_,id,out⟩ := Probe.sequence history
    cases out; cases done
    exact ⟨v,open_iff.mp read,.log (current_head id)⟩
  | recover =>
    obtain ⟨v,read,h⟩ := Probe.sequence ok
    obtain ⟨_,query,done⟩ := Probe.sequence h
    obtain ⟨_,scan,out⟩ := Probe.sequence query
    obtain ⟨rfl,closed⟩ := audit_all scan
    cases out; cases done
    exact ⟨v,open_iff.mp read,.recover closed⟩
  | list id =>
    obtain ⟨v,read,h⟩ := Probe.sequence ok
    obtain ⟨_,body,done⟩ := Probe.sequence h
    obtain ⟨_,entries,out⟩ := Probe.sequence body
    obtain ⟨_,_,root,_⟩ := listing entries
    cases out; cases done
    exact ⟨v,open_iff.mp read,.list (read_parent root).1 entries⟩
  | cat id path =>
    obtain ⟨v,read,h⟩ := Probe.sequence ok
    obtain ⟨_,query,out⟩ := Probe.sequence h
    cases out
    have result := cat_bytes query
    exact ⟨v,open_iff.mp read,.cat result.1 result.2⟩
  | branch name id =>
    obtain ⟨v,read,h⟩ := Probe.sequence ok
    obtain ⟨_,built,out⟩ := Probe.sequence h
    cases out
    exact ⟨v,.branch (open_iff.mp read) built⟩
  | edit cmd name id =>
    obtain ⟨v,read,h⟩ := Probe.sequence ok
    obtain ⟨_,built,out⟩ := Probe.sequence h
    cases out
    exact ⟨v,.edit (open_iff.mp read) built⟩
  | merge name id other guard =>
    obtain ⟨v,read,h⟩ := Probe.sequence ok
    obtain ⟨_,built,out⟩ := Probe.sequence h
    cases out
    exact ⟨v,.merge (open_iff.mp read) built⟩

theorem Command.response {c : Command} {args path t}
    (which : route args = some (path,c.words)) (run : Script.Runs (choose args) t 0) :
    ∃ data input dir opening lock parent before rest closed action bytes out,
      c.Input data input ∧ Reply.errno out = 0 ∧
      OpenedDir path c.create dir opening ∧ Reply.errno lock = 0 ∧
      (if c.create then Script.Runs (syncParent dir) parent true else parent = []) ∧
      t = input ++ opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ before ++ rest ++
        [(⟨.close,dir,[]⟩,closed),(⟨.write,1,bytes⟩,out)] ∧
      Script.Runs ((c.plan data).run dir) before (.ok action) ∧
      Script.Runs (finish dir (.ok action)) rest (.ok bytes) ∧
      Probe.ReadOnly before ∧ ∀ f, Probe.Names f → Probe.Reads dir f before →
        (action = .answer bytes ∧ rest = [] ∧ ∃ v, OnDisk f v ∧ Answered f v c bytes) ∨
          ∃ p v fd, action = .publish p ∧ Prepared f data p c v ∧ bytes = idLine p.row.next ∧
            Script.Runs (finish dir (.ok (.publish p))) rest (.ok bytes) ∧
            Step.Completed dir 0 (Step.program p.batch p.bytes) rest fd := by
  obtain ⟨_,data,input,dir,o,l,s,a,b,cl,action,bytes,out,stdin,opened,lock,sync,eq,sent,read,done⟩ :=
    completed which run
  refine ⟨data,input,dir,o,l,s,a,b,cl,action,bytes,out,stdin,sent,opened,lock,sync,eq,
    read,done,Probe.readonly _ _ read,?_⟩
  intro f names stable
  have result := produced (Probe.reads_refine _ names read stable)
  cases action with
  | answer => cases done; exact .inl ⟨rfl,rfl,result⟩
  | publish p =>
    obtain ⟨v,prepared⟩ := result
    obtain ⟨line,fd,proof⟩ := receipt_trace done
    exact .inr ⟨p,v,fd,rfl,prepared,line,done,proof⟩

-- One bridge for every writer form, using only the actual command
-- evidence from response and the stated storage and framing conditions.
theorem Prepared.certificate {f data p c v}
    (built : Prepared f data p c v) (healthy : ClosedLog f v.log)
    (inj : Function.Injective utf8) (fits : ShortStrings)
    (limit : BoundedObjects (overlay f p.batch)) :
    Ready f v p ∧ Admitted f p ∧ Recoverable (overlay f p.batch) (installed p) := by
  have source : v = .blank ∨ Probe.inspect f openView = .ok v := by
    cases built with
    | init => exact .inl rfl
    | branch disk _ | edit disk _ | merge disk _ => exact .inr (open_iff.mpr disk)
  have ready : Ready f v p := by
    cases built with
    | init ok => exact init_ready ok inj limit
    | branch disk ok =>
      have nonempty := (opened (open_iff.mpr disk)).2.1
      exact fork_ready healthy (by simpa [View.log,events] using nonempty) ok
    | edit _ ok => exact patch_ready healthy ok inj limit
    | merge _ ok => exact merge_ready healthy ok inj limit
  have admit := ready.admitted fits source healthy
  exact ⟨ready,admit,admit.installs (by rw [ready.prior]; exact healthy)⟩

end Tig
