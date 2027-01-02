import ManifestTrace
import Listed
import Query

namespace Tig.Listing
open Probe
attribute [local instance] probeLaws

variable {dir : UInt32} {f : Files} {tree m : Entries} {t : Trace}
  {groups : List Entries} {v : View} {id : String}

private theorem snoc {α β} {rel : α → β → Prop} {xs ys a b}
    (pairs : Matches rel xs ys) (last : rel a b) : Matches rel (xs ++ [a]) (ys ++ [b]) := by
  induction pairs with
  | nil => exact .cons last .nil
  | cons one _ ih => exact .cons one ih

private theorem leaves {xs} (good : ∀ p ∈ (xs : Entries), BlobBacked f p.2) :
    inspect f (checkBlobs [] xs) = .ok () := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨_,stored⟩ := good p (.head _)
    apply Probe.chain
    · apply Probe.chain (readable_blob stored)
      rfl
    · exact ih fun item mem => good item (.tail _ mem)

theorem Checked.pairs (h : Checked dir tree t groups) (stable : Stable dir f t) :
    Matches (fun e items => inspect f (group e) = .ok items) tree groups := by
  induction h with
  | start => exact .nil
  | add prior read kids ih =>
    obtain ⟨left,right⟩ := stable.split prior.walk (read.walk.join kids.walk)
    obtain ⟨first,last⟩ := right.split read.walk kids.walk
    obtain ⟨raw,hit,parse⟩ := Scan.decoded read
    apply snoc (ih left)
    unfold group
    apply Probe.chain
    · apply Probe.chain (readable_object (hit.observed first))
      exact (Probe.inspect_lift _ _).trans parse
    · apply Probe.chain (leaves ?_)
      · rfl
      intro p mem
      obtain ⟨_,data,file,ok⟩ := kids.links last (g := f) (.refl f) p mem
      exact ⟨data,tag_sound ok ▸ file⟩

theorem Checked.stable (h : Checked dir tree t groups) (stable : Stable dir f t) :
    inspect f (tree.mapM group) = .ok groups := by
  have paired := h.pairs stable
  clear h stable
  induction paired with
  | nil => rfl
  | cons one _ ih =>
    rw [List.mapM_cons]
    apply Probe.chain one
    apply Probe.chain ih
    rfl

theorem Manifest.inspected (h : Manifest dir v id t m) (stable : Stable dir f t) :
    inspect f (v.entries id) = .ok m := by
  obtain ⟨s,_,_,_,rfl,root,checked,rfl⟩ := h
  obtain ⟨left,right⟩ := stable.split root.walk checked.walk
  cases root with
  | read seen read =>
    obtain ⟨raw,hit,parse⟩ := Scan.decoded read
    have root : inspect f (v.root id) = .ok s := by
      simp only [View.root,seen,if_true]
      apply Probe.chain (readable_object (hit.observed left))
      exact (Probe.inspect_lift _ _).trans parse
    apply Probe.chain root
    apply Probe.chain (checked.stable right)
    rfl

def Exact (f : Files) (id : String) (m : Entries) :=
  TreeBacked f id ∧ Query.Shape false m ∧ ∀ q, Query.lookupID f id q = some (m.lookup q)

-- Compare the two independently defined queries through the result of
-- cat. A missing path and a present empty blob give different replies.
theorem exact_listing (ok : inspect f (v.entries id) = .ok m) : Exact f id m := by
  obtain ⟨pub,tree,all⟩ := listing_closed ok
  obtain ⟨sorted,_,fields⟩ := listing_shape ok
  refine ⟨tree,⟨sorted,fun p mem => (fields p mem).2.2⟩,?_⟩
  intro q
  obtain ⟨data,listed,answer,_⟩ := all q
  obtain ⟨s,auth,links⟩ := tree
  obtain ⟨other,value⟩ := TreeBacked.value ⟨s,auth,links⟩ auth q
  have same := answer.symm.trans (value.read auth (.refl f) pub)
  have eq : data = other := by
    cases data <;> cases other <;> simp [expectedRead] at same ⊢
    exact same
  rw [Query.by_id auth.1 auth.2.1 auth.2.2,listed,eq]
  exact (Query.located value.1).1

theorem Manifest.exact (h : Manifest dir v id t m) (stable : Stable dir f t) :
    Exact f id m := exact_listing (h.inspected stable)

end Tig.Listing
