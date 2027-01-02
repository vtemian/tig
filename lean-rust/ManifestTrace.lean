import TraceFailure

namespace Tig.Listing
open Probe
attribute [local instance] probeLaws

def group (edge : String × String) : Probe Entries := do
  let items ← child [] edge.1 edge.2
  checkBlobs [] items
  return items

-- Each completed slot contributes a whole decoded group in the same
-- order as the mapM in View.entries. Only then can sorting take place.
inductive Checked (dir : UInt32) : Entries → Trace → List Entries → Prop where
  | start : Checked dir [] [] []
  | add {xs t prior tag id x y items} : Checked dir xs t prior →
      Decoded dir [] id (buckets tag) x (.ok items) →
      Children dir [] blobs items y none →
      Checked dir (xs ++ [(tag,id)]) (t ++ (x ++ y)) (prior ++ [items])

variable {dir : UInt32} {xs ys : Entries} {t u : Trace} {prior : List Entries}
  {v : View} {id e : String}

def Failed (dir : UInt32) (tree : Entries) (t : Trace) (e : String) :=
  ∃ before key id rest groups x y, tree = before ++ (key,id)::rest ∧ t = x ++ y ∧
    Checked dir before x groups ∧
    (Decoded dir [] id (buckets key) y (.error e) ∨ ∃ items first last,
      y = first ++ last ∧ Decoded dir [] id (buckets key) first (.ok items) ∧
      Children dir [] blobs items last (some e))

theorem Checked.walk (h : Checked dir xs t prior) : Walk dir t := by
  induction h with
  | start => exact .still
  | add _ read checked ih => exact ih.join (read.walk.join checked.walk)

theorem Checked.done {groups} (h : Checked dir xs t prior)
    (run : Script.Runs ((ys.mapM group).run dir) u (.ok groups)) :
    Checked dir (xs ++ ys) (t ++ u) (prior ++ groups) := by
  induction ys generalizing t u xs prior groups with
  | nil => cases run; simpa using h
  | cons p ys ih =>
    rcases p with ⟨key,id⟩
    rw [List.mapM_cons] at run
    obtain ⟨items,x,_,rfl,one,tail⟩ := split_run run
    obtain ⟨rest,y,_,rfl,more,done⟩ := split_run tail
    cases done
    unfold group at one
    obtain ⟨_,first,_,rfl,read,next⟩ := split_run one
    obtain ⟨_,last,_,rfl,children,done⟩ := split_run next
    cases done
    have step := h.add (tag := key) (decoded read) (check_blobs children)
    simpa [List.append_assoc] using ih step more

theorem Checked.failed (h : Checked dir xs t prior)
    (run : Script.Runs ((ys.mapM group).run dir) u (.error e)) :
    Failed dir (xs ++ ys) (t ++ u) e := by
  induction ys generalizing t u xs prior with
  | nil => cases run
  | cons p ys ih =>
    rcases p with ⟨key,id⟩
    rw [List.mapM_cons] at run
    rcases split_any run with ⟨_,eq,bad⟩ | ⟨items,x,y,rfl,good,tail⟩
    · cases eq
      refine ⟨xs,key,id,ys,prior,t,u,rfl,rfl,h,?_⟩
      unfold group at bad
      rcases split_any bad with ⟨_,eq,child⟩ | ⟨items,first,last,rfl,read,rest⟩
      · cases eq; exact .inl (decoded child)
      · rcases split_any rest with ⟨_,eq,fail⟩ | ⟨_,_,_,_,_,done⟩
        · cases eq; exact .inr ⟨_,_,_,rfl,decoded read,check_blobs fail⟩
        · cases done
    · rcases split_any tail with ⟨_,eq,more⟩ | ⟨_,_,_,_,_,done⟩
      · cases eq
        unfold group at good
        obtain ⟨_,first,_,rfl,read,next⟩ := split_run good
        obtain ⟨_,last,_,rfl,children,done⟩ := split_run next
        cases done
        have step := h.add (tag := key) (decoded read) (check_blobs children)
        simpa [List.append_assoc] using ih step more
      · cases done

def Manifest (dir : UInt32) (v : View) (id : String) (t : Trace) (out : Entries) :=
  ∃ s x y groups, t = x ++ y ∧ Lookup.Root dir [] v.log id x (.ok s) ∧
    Checked dir s.tree y groups ∧ out = sortedByKey groups.flatten

def Broken (dir : UInt32) (v : View) (id : String) (t : Trace) (e : String) :=
  Lookup.Root dir [] v.log id t (.error e) ∨ ∃ s x y, t = x ++ y ∧
    Lookup.Root dir [] v.log id x (.ok s) ∧ Failed dir s.tree y e

theorem listed {out} (run : Script.Runs ((v.entries id).run dir) t (.ok out)) :
    Manifest dir v id t out := by
  unfold View.entries at run
  obtain ⟨s,x,_,rfl,root,rest⟩ := split_run run
  obtain ⟨groups,y,_,rfl,read,done⟩ := split_run rest
  cases done
  exact ⟨s,x,y,groups,by rw [List.append_nil],Lookup.root root,
    Checked.done .start (ys := s.tree) read,rfl⟩

theorem failed (run : Script.Runs ((v.entries id).run dir) t (.error e)) :
    Broken dir v id t e := by
  unfold View.entries at run
  rcases split_any run with ⟨_,eq,bad⟩ | ⟨s,x,y,rfl,root,rest⟩
  · cases eq; exact .inl (Lookup.root bad)
  · rcases split_any rest with ⟨_,eq,bad⟩ | ⟨_,_,_,_,_,done⟩
    · cases eq; exact .inr ⟨s,x,y,rfl,Lookup.root root,Checked.failed .start (ys := s.tree) bad⟩
    · cases done

theorem Failed.walk (h : Failed dir xs t e) : Walk dir t := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,checked,bad⟩ := h
  apply checked.walk.join
  rcases bad with lost | ⟨_,_,_,rfl,got,fail⟩
  · exact lost.walk
  · exact got.walk.join fail.walk

theorem ordinary (h : Broken dir v id t e) : TraceFailure.Normal e := by
  rcases h with root | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,bad⟩
  · exact TraceFailure.root root
  rcases bad with lost | ⟨_,_,_,_,_,fail⟩
  · exact TraceFailure.bucket lost
  · obtain ⟨_,_,_,_,_,_,_,_,_,err⟩ := fail.first_failure
    exact TraceFailure.blob err

theorem broken {f} (present : seen v.log id = true) (tree : TreeBacked f id)
    (reads : Available dir f t) (h : Broken dir v id t e) : False := by
  rcases h with root | ⟨s,x,y,rfl,root,fail⟩
  · cases root with
    | absent => grind
    | read _ bad => exact Probe.readable_root bad reads tree
  obtain ⟨_,auth,children⟩ := tree
  obtain ⟨left,right⟩ := reads.split root.walk fail.walk
  cases root with
  | read _ got =>
    cases got.root left auth
    obtain ⟨_,key,k,_,_,_,_,same,rfl,checked,bad⟩ := fail
    obtain ⟨items,obj,parse,_,links⟩ := children (key,k)
      (by rw [same]; exact List.mem_append_right _ (.head _))
    rcases bad with lost | ⟨_,_,_,rfl,good,fail⟩
    · cases lost.available (right.split checked.walk lost.walk).2 obj parse
    · have here := (right.split checked.walk (good.walk.join fail.walk)).2
      obtain ⟨first,last⟩ := here.split good.walk fail.walk
      cases good.available first obj parse
      obtain ⟨_,p,k,_,_,_,same,rfl,before,failed⟩ := fail.first_failure
      obtain ⟨data,file⟩ := (links (p,k)
        (by rw [same]; exact List.mem_append_right _ (.head _))).2
      cases failed.available (last.split before.walk failed.walk).2 file (tag_exact "blob" data)

-- Preserve which of the three reads failed, even when earlier
-- manifests succeeded and the dictionary has grown in between.
def FailedInputs (dir : UInt32) (v : View) (base ours incoming : String) (t : Trace) (e : String) :=
  Broken dir v base t e ∨ ∃ old x more, t = x ++ more ∧ Manifest dir v base x old ∧
    (Broken dir v ours more e ∨ ∃ left y z, more = y ++ z ∧
      Manifest dir v ours y left ∧ Broken dir v incoming z e)

theorem inputs {base ours incoming} (h : FailedInputs dir v base ours incoming t e) :
    TraceFailure.Normal e := by
  rcases h with bad | ⟨_,_,_,_,_,bad | ⟨_,_,_,_,_,bad⟩⟩ <;> exact ordinary bad

theorem merge_inputs {name other guard out ancestor}
    (h : Script.Runs ((v.mergeInto name id other guard).run dir) t out)
    (current : Precheck v name id = none)
    (valid : guard.any (fun key => !hexWord 64 key) = false)
    (chosen : base v.log id other = .ok ancestor) :
    (∃ e, out = .error e ∧ FailedInputs dir v ancestor id other t e ∧ TraceFailure.Normal e) ∨
    ∃ b x y first second third rest, t = first ++ (second ++ (third ++ rest)) ∧
      Manifest dir v ancestor first b ∧ Manifest dir v id second x ∧ Manifest dir v other third y ∧
      match plan b x y with
      | .error e => rest = [] ∧ out = .error e
      | .ok changes => EditTrace dir v name id other guard [] changes rest out := by
  have observed := merge_trace h
  simp only [MergeTrace,current,valid,Bool.false_eq_true,if_false,chosen] at observed
  rcases observed with ⟨msg,rfl,bad⟩ | ⟨b,first,_,rfl,old,more⟩
  · exact .inl ⟨_,rfl,.inl (failed bad),ordinary (failed bad)⟩
  rcases more with ⟨msg,rfl,bad⟩ | ⟨x,second,_,rfl,ours,more⟩
  · exact .inl ⟨_,rfl,.inr ⟨_,_,_,rfl,listed old,.inl (failed bad)⟩,ordinary (failed bad)⟩
  rcases more with ⟨msg,rfl,bad⟩ | ⟨y,third,rest,rfl,theirs,result⟩
  · exact .inl ⟨_,rfl,.inr ⟨_,_,_,rfl,listed old,.inr ⟨_,_,_,rfl,listed ours,failed bad⟩⟩,
      ordinary (failed bad)⟩
  exact .inr ⟨b,x,y,first,second,third,rest,rfl,listed old,listed ours,listed theirs,result⟩

end Tig.Listing
