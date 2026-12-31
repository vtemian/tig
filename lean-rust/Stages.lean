import Failure
import Listed

namespace Tig

attribute [local instance] probeLaws

-- Once an address has been computed, only an occupied name can
-- prevent reservation in the stable file model.
def Occupied (f : Probe.Files) (batch : Batch) (data : Bytes) (e : String) :=
  ∃ old, Probe.inspect f (probeFile batch (address data)) = .ok (some old) ∧
    ((address old ≠ address data ∧ e = "object digest mismatch") ∨
     (address old = address data ∧ old ≠ data ∧ e = "object collision"))

theorem failed_reservation {f batch data e}
    (bad : Probe.inspect f (stage batch data) = .error e) : Occupied f batch data e := by
  unfold stage at bad
  rcases stopped bad with fail | ⟨prior,read,tail⟩
  · simp [probeFile,address_valid] at fail
    split at fail
    · contradiction
    · rw [Probe.inspect_get] at fail; contradiction
  rcases stopped tail with fail | ⟨_,_,done⟩
  · rw [Probe.inspect_lift] at fail
    cases prior with
    | none => contradiction
    | some old =>
      refine ⟨old,read,?_⟩
      by_cases good : address old = address data <;> by_cases same : old = data <;>
        simp [reserveFile,verified,reserve,Bind.bind,Except.bind,pure,Except.pure,good,same] at fail ⊢ <;>
          grind
  · contradiction

def FailedPatch (f : Probe.Files) (batch : Batch) (edits : Patch) (e : String) :=
  ∃ before key bytes tail changes state, edits = before ++ (key,some bytes) :: tail ∧
    Probe.inspect f (stagePatch batch before) = .ok (changes,state) ∧
    Occupied f state (tagged "blob" bytes) e

theorem failed_patch {f batch edits e}
    (bad : Probe.inspect f (stagePatch batch edits) = .error e) : FailedPatch f batch edits e := by
  induction edits generalizing batch with
  | nil => contradiction
  | cons edit edits ih =>
    obtain ⟨path,_ | bytes⟩ := edit
    · rw [stagePatch] at bad
      rcases stopped bad with fail | ⟨⟨_,_⟩,_,done⟩
      · obtain ⟨pre,k,data,more,c,b,rfl,ok,why⟩ := ih fail
        exact ⟨(path,none)::pre,k,data,more,(path,none)::c,b,rfl,by
          rw [stagePatch]; exact Probe.chain ok rfl,why⟩
      · contradiction
    · rw [stagePatch] at bad
      rcases stopped bad with fail | ⟨⟨id,next⟩,staged,rest⟩
      · exact ⟨[],path,bytes,edits,[],batch,rfl,rfl,failed_reservation fail⟩
      rcases stopped rest with fail | ⟨⟨_,_⟩,_,done⟩
      · obtain ⟨pre,k,data,more,c,b,rfl,ok,why⟩ := ih fail
        exact ⟨(path,some bytes)::pre,k,data,more,(path,some id)::c,b,rfl,by
          rw [stagePatch]; exact Probe.chain staged (Probe.chain ok rfl),why⟩
      · contradiction

def FailedScan (f : Probe.Files) (b : Batch) (tree : Entries) (e : String) :=
  ∃ before tag key rest, tree = before ++ (tag,key) :: rest ∧
    (∀ pair ∈ before, ∃ items, Probe.inspect f (child b pair.1 pair.2) = .ok items) ∧
    Probe.inspect f (child b tag key) = .error e

theorem failed_scan {f b tree e} (bad : Probe.inspect f (scanChildren tree b) = .error e) :
    FailedScan f b tree e := by
  induction tree with
  | nil => contradiction
  | cons pair tail ih =>
    obtain ⟨tag,key⟩ := pair
    unfold scanChildren at bad
    rw [List.forIn_cons] at bad
    rcases stopped bad with fail | ⟨step,one,rest⟩
    · rcases stopped fail with err | ⟨_,_,done⟩
      · exact ⟨[],tag,key,tail,rfl,by simp,err⟩
      · contradiction
    obtain ⟨items,read,done⟩ := Probe.sequence one
    cases done
    obtain ⟨pre,x,y,more,rfl,earlier,err⟩ := ih rest
    refine ⟨(tag,key)::pre,x,y,more,rfl,?_,err⟩
    intro edge mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨items,read⟩
    · exact earlier edge old

def FailedFold {α σ} (f : Probe.Files) (step : σ → α → Probe σ) (start : σ)
    (xs : List α) (e : String) :=
  ∃ x state, Audit.Reached f step start xs x state ∧ Probe.inspect f (step state x) = .error e

-- The failure is attributed to one stage after *all* earlier stages
-- have succeeded. Fold witnesses keep the state at the first failing item.
def EditStage (f : Probe.Files) (v : View) (name first second : String) (guard : Option String)
    (batch : Batch) (changes : Changes) (e : String) :=
  Probe.inspect f (v.root first) = .error e ∨
  ∃ root, Probe.inspect f (v.root first) = .ok root ∧ (
    FailedFold f (prefetch root.tree batch) [] changes e ∨
    ∃ inputs, Probe.inspect f (changes.foldlM (prefetch root.tree batch) []) = .ok inputs ∧ (
      rebuild root.tree inputs changes = .error e ∨
      ∃ dirty, rebuild root.tree inputs changes = .ok dirty ∧ (
        FailedFold f saveBucket (root.tree,batch) dirty e ∨
        ∃ tree more, Probe.inspect f (dirty.foldlM saveBucket (root.tree,batch)) = .ok (tree,more) ∧
          let sorted := sortedByKey tree
          let bytes := snapshot ⟨first,second,sorted⟩
          FailedScan f more sorted e ∨
          Probe.inspect f (scanChildren sorted more) = .ok .unit ∧ (
            Occupied f more bytes e ∨
            ∃ key all, Probe.inspect f (stage more bytes) = .ok (key,all) ∧
              if guard.any (· != key) then e = "conflict" else
                Probe.inspect f (prepare v all ⟨name,first,key⟩ guard) = .error e))))

theorem failed_edit {f v name first second guard batch changes e}
    (bad : Probe.inspect f (View.edit v name first second guard batch changes) = .error e) :
    EditStage f v name first second guard batch changes e := by
  unfold View.edit at bad
  rcases stopped bad with fail | ⟨root,read,h⟩
  · exact .inl fail
  refine .inr ⟨root,read,?_⟩
  rcases stopped h with fail | ⟨inputs,fetched,h⟩
  · exact .inl (Audit.at_failure fail)
  refine .inr ⟨inputs,fetched,?_⟩
  rcases stopped h with fail | ⟨dirty,rebuilt,h⟩
  · rw [Probe.inspect_lift] at fail; exact .inl fail
  rw [Probe.inspect_lift] at rebuilt
  refine .inr ⟨dirty,rebuilt,?_⟩
  rcases stopped h with fail | ⟨⟨tree,more⟩,saved,h⟩
  · exact .inl (Audit.at_failure fail)
  refine .inr ⟨tree,more,saved,?_⟩
  rcases stopped h with fail | ⟨⟨⟩,scan,h⟩
  · exact .inl (failed_scan fail)
  refine .inr ⟨scan,?_⟩
  rcases stopped h with fail | ⟨⟨key,all⟩,staged,h⟩
  · exact .inl (failed_reservation fail)
  refine .inr ⟨key,all,staged,?_⟩
  dsimp only at h ⊢
  split at h
  · next wrong => rw [if_pos wrong]; cases h; rfl
  · next ok => rw [if_neg ok]; exact h

def PatchStage (f : Probe.Files) (v : View) (name first : String) (parse : Unit → Result Patch)
    (e : String) :=
  Probe.inspect f (v.expect name first) = .error e ∨
    Probe.inspect f (v.expect name first) = .ok () ∧ (parse () = .error e ∨
      ∃ edits, parse () = .ok edits ∧ (FailedPatch f [] edits e ∨
        ∃ changes batch, Probe.inspect f (stagePatch [] edits) = .ok (changes,batch) ∧
          EditStage f v name first "" none batch changes e))

theorem patch_stage {f v name first parse e}
    (bad : Probe.inspect f (View.patch v name first parse) = .error e) :
    PatchStage f v name first parse e := by
  unfold View.patch at bad
  rcases stopped bad with fail | ⟨⟨⟩,cas,h⟩
  · exact .inl fail
  refine .inr ⟨cas,?_⟩
  rcases stopped h with fail | ⟨edits,parsed,h⟩
  · rw [Probe.inspect_lift] at fail; exact .inl fail
  rw [Probe.inspect_lift] at parsed
  refine .inr ⟨edits,parsed,?_⟩
  rcases stopped h with fail | ⟨⟨changes,batch⟩,stage,h⟩
  · exact .inl (failed_patch fail)
  exact .inr ⟨changes,batch,stage,failed_edit h⟩

def MergeStage (f : Probe.Files) (v : View) (name first second : String) (guard : Option String)
    (e : String) :=
  Probe.inspect f (v.expect name first) = .error e ∨
    Probe.inspect f (v.expect name first) = .ok () ∧
      if guard.any (fun id => !hexWord 64 id) then e = "invalid required ID" else
        base v.log first second = .error e ∨
        ∃ shared, base v.log first second = .ok shared ∧ (
          Probe.inspect f (v.entries shared) = .error e ∨
          ∃ b, Probe.inspect f (v.entries shared) = .ok b ∧ (
            Probe.inspect f (v.entries first) = .error e ∨
            ∃ x, Probe.inspect f (v.entries first) = .ok x ∧ (
              Probe.inspect f (v.entries second) = .error e ∨
              ∃ y, Probe.inspect f (v.entries second) = .ok y ∧ (
                (e = "conflict" ∧ FileConflict f v shared first second b x y) ∨
                ∃ changes, plan b x y = .ok changes ∧
                  EditStage f v name first second guard [] changes e))))

theorem merge_stage {f v name first second guard e}
    (bad : Probe.inspect f (View.mergeInto v name first second guard) = .error e) :
    MergeStage f v name first second guard e := by
  unfold View.mergeInto at bad
  rcases stopped bad with fail | ⟨⟨⟩,cas,h⟩
  · exact .inl fail
  refine .inr ⟨cas,?_⟩
  split at h
  · next invalid => rw [if_pos invalid]; cases h; rfl
  next valid =>
    rw [if_neg valid]
    rcases stopped h with impossible | ⟨⟨⟩,_,h⟩
    · contradiction
    rcases stopped h with fail | ⟨shared,found,h⟩
    · rw [Probe.inspect_lift] at fail; exact .inl fail
    rw [Probe.inspect_lift] at found
    refine .inr ⟨shared,found,?_⟩
    rcases stopped h with fail | ⟨b,baseRead,h⟩
    · exact .inl fail
    refine .inr ⟨b,baseRead,?_⟩
    rcases stopped h with fail | ⟨x,left,h⟩
    · exact .inl fail
    refine .inr ⟨x,left,?_⟩
    rcases stopped h with fail | ⟨y,right,h⟩
    · exact .inl fail
    refine .inr ⟨y,right,?_⟩
    rcases stopped h with fail | ⟨changes,planned,h⟩
    · rw [Probe.inspect_lift] at fail
      have conflict : e = "conflict" := by
        simp only [plan] at fail
        split at fail <;> cases fail
        rfl
      subst e
      exact .inl ⟨rfl,stored_conflict baseRead left right fail⟩
    rw [Probe.inspect_lift] at planned
    exact .inr ⟨changes,planned,failed_edit h⟩

def BuildStage (f : Probe.Files) (v : View) (data : Bytes) (e : String) : Command → Prop
  | .edit cmd name first => PatchStage f v name first (fun _ => cmd.parse data) e
  | .merge name first second guard => MergeStage f v name first second guard e
  | _ => False

private theorem published_error {f p e}
    (bad : Probe.inspect f (p >>= fun x => pure (Plan.publish x)) = .error e) :
    Probe.inspect f p = .error e := by
  rcases stopped bad with fail | ⟨_,_,done⟩
  · exact fail
  · contradiction

-- A real failing planner trace for put/rm/snapshot/merge. A failed
-- Linux operation is separated from a completed read with bad bytes.
theorem failed_build {c : Command} {data dir t f e}
    (kind : match c with | .edit .. | .merge .. => True | _ => False)
    (run : Script.Runs (Probe.run dir (c.plan data)) t (.error e))
    (io : Probe.Attempt dir f t) :
    (Probe.Missing e ∧ ∃ pre last, t = pre ++ last ∧ Probe.Reads dir f pre ∧ Probe.Failure dir last) ∨
      Unloaded f e ∨ ∃ v, OnDisk f v ∧ BuildStage f v data e c := by
  rcases Probe.attempted (names_consistent f) run io with ⟨_,bad⟩ | ⟨_,pre,last,eq,why,rfl,h,k⟩
  · right
    cases c <;> try contradiction
    case edit =>
      rcases stopped bad with early | ⟨v,read,late⟩
      · exact .inl (load_failure early)
      exact .inr ⟨v,open_iff.mp read,patch_stage (published_error late)⟩
    case merge =>
      rcases stopped bad with early | ⟨v,read,late⟩
      · exact .inl (load_failure early)
      exact .inr ⟨v,open_iff.mp read,merge_stage (published_error late)⟩
  · cases eq
    exact .inl ⟨why,pre,last,rfl,h,k⟩

end Tig
