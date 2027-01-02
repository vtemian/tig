import PatchReceipt

namespace Tig.Tx
open Numbered WireFrame Continuity

variable {dir : UInt32} {load ops tail first second third : Trace} {p : Proposal} {v : View}
  {a : Dictionary} {seed : a.Seeded} {ids : List Nat} {front : Bytes}
  {name id other path base : String} {g : Option String} {args : List String} {t : Trace}
  {old left right : Entries} {changes : Changes}

def MergedAt (dir : UInt32) (work ops : Trace) (p : Proposal) (base id other : String) :=
  ∀ (image : Trace → Probe.Files) (pre : Trace), Probe.Stable dir (image pre) work →
    Visibility.Honors image dir pre (Renames.ordered p.batch) ops →
    BoundedObjects (image (pre ++ ops)) → Closed (image pre) (p.prior.rows.map Prod.fst) →
    let final := image (pre ++ ops)
    MergeImages.Outcome final base id other p.row.next ∧
    ∀ q, ∃ prior ours theirs result, Readback final base q prior ∧ Readback final id q ours ∧
      Readback final other q theirs ∧ Readback final p.row.next q result ∧
      MergeImages.Merged prior ours theirs result

-- Fix all three manifests and the selected base before interpreting
-- the reads. Only this readback requires stability of the manifest walk.
theorem merged_at (original : Listing.Manifest dir v base first old)
    (ours : Listing.Manifest dir v id second left) (theirs : Listing.Manifest dir v other third right)
    (rule : plan old left right = .ok changes)
    (issued : IssuedEdit dir v load ops a seed ids front name id other g [] [] changes tail p) :
    MergedAt dir ((first ++ (second ++ third)) ++ tail) ops p base id other := by
  intro image pre stable host limit closed
  obtain ⟨_,_,_,_,walk,effect,_⟩ := issued
  have work : Probe.Walk dir tail := walk
  obtain ⟨all,edit⟩ := stable.split (Listing.walks original ours theirs) work
  obtain ⟨_,_,_,grow,_,_,tree,files,_⟩ := (effect image pre edit host limit).1.2.2 closed
  have outcome := MergeImages.installed original ours theirs rule all grow files
  obtain ⟨x,more⟩ := all.split original.walk (ours.walk.join theirs.walk)
  obtain ⟨y,z⟩ := more.split ours.walk theirs.walk
  have b := grow.tree (original.exact x).1
  have l := grow.tree (ours.exact y).1
  have r := grow.tree (theirs.exact z).1
  refine ⟨outcome,?_⟩
  intro q
  obtain ⟨_,_,_,_,u,w,h,k,joined⟩ := MergeImages.complete outcome b l r tree q
  exact ⟨_,_,_,_,readback b u,readback l w,readback r h,readback tree k,joined⟩

theorem cli_merge (which : route args = some (path,Command.words (.merge name id other g)))
    (run : Script.Runs (choose args) t 0) :
    ∃ dir v load ops ids front p, ∃ (a : Dictionary) (seed : a.Seeded),
    ∃ base old left right first second third changes tail,
      let work := (first ++ (second ++ third)) ++ tail
      Success (.merge name id other g) path t dir [] v load work ops a seed ids front p ∧
      PatchDecision.Passed v name id ∧ MergeDecision.valid g ∧
      (g = none ∨ g = some p.row.next) ∧
      MergeSource.Selected a (MergeDecision.events v) (Ancestry.numbered (a.index seed) v)
        id other base ∧
      Listing.Manifest dir v base first old ∧ Listing.Manifest dir v id second left ∧
      Listing.Manifest dir v other third right ∧ plan old left right = .ok changes ∧
      Choices.Resolved old left right changes ∧
      IssuedEdit dir v load ops a seed ids front name id other g [] [] changes tail p ∧
      MergedAt dir work ops p base id other := by
  obtain ⟨dir,data,v,load,work,ops,ids,front,p,a,seed,ok,ran⟩ :=
    success (c := .merge name id other g) rfl
      (fun _ v => v.mergeInto name id other g) (fun _ _ => rfl) which run
  have ⟨_,_,_,_,setup,opened,sent⟩ := ok
  have ⟨_,_,_,_,input,_⟩ := setup
  have blank : data = [] := input.1
  subst data
  obtain ⟨changes,tail,⟨pass,valid,pre,rfl,_,base,old,left,right,first,second,third,
    chosen,rfl,original,ours,theirs,rule,resolved⟩,accepted,_⟩ := MergeDecision.approved opened.source ran
  have issued := issued_edit opened pass.2.1 (.nil []) (by simp) accepted sent
  exact ⟨dir,v,load,ops,ids,front,p,a,seed,base,old,left,right,first,second,third,changes,tail,
    ok,pass,valid,issued.2.2.2.1,chosen,original,ours,theirs,rule,resolved,issued,
    merged_at original ours theirs rule issued⟩

end Tig.Tx
