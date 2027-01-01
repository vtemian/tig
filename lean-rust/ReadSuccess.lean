import Existing
import ManifestExact

namespace Tig.Existing
open Numbered WireIndex

variable {args : List String} {path id q : String} {dir : UInt32} {v : View} {t : Trace}

theorem listed (present : seen v.log id = true) :
    Listed (utf8 id) (events v).reverse := by
  change seen (Numbered.history v.rows.reverse) id = true at present
  unfold events Listed
  rw [List.map_reverse,List.mem_reverse]
  generalize v.rows.reverse = rows at *
  induction rows with
  | nil => contradiction
  | cons b bs ih =>
    change ((b.1.next == id) || seen (Numbered.history bs) id) = true at present
    change utf8 id ∈ utf8 b.1.next :: _
    rcases Bool.or_eq_true_iff.mp present with hit | rest
    · rw [eq_of_beq hit]; exact .head _
    · exact .tail _ (ih rest)

def Published (v : View) (id : String) :=
  Listed (utf8 id) (events v).reverse ∧
  ∀ (d : Dictionary) (seed : d.Seeded), d.Covers v.rows.reverse →
    let rs := entries (d.index seed) v.rows.reverse
    audit rs = true → ∀ e, d.Keeps e →
      ∃ i, e.lookup (utf8 id) = some i ∧ published i rs ≠ 0

theorem known (present : seen v.log id = true) : Published v id := by
  have yes := listed present
  refine ⟨yes,?_⟩
  intro d seed all rs ok e grow
  exact known_id (lift_aligned grow (Correspondence.actual seed all)) ok yes

theorem cat_case {out} (run : Script.Runs ((after (.cat id q) [] v).run dir) t out) :
    (∃ e, out = .error e ∧ Lookup.Looked dir [] v.log id q t (.error e)) ∨
    ∃ bytes, out = .ok (.answer bytes) ∧ Published v id ∧
      Lookup.Looked dir [] v.log id q t (.ok bytes) := by
  unfold after at run
  rcases Probe.split_any run with ⟨e,rfl,failed⟩ | ⟨bytes,_,_,rfl,read,done⟩
  · exact .inl ⟨_,rfl,Lookup.cat failed⟩
  · cases done
    rw [List.append_nil]
    have looked := Lookup.cat read
    refine .inr ⟨bytes,rfl,?_,looked⟩
    cases looked with
    | read root _ => cases root with | read pub _ => exact known pub

theorem list_case {out} (run : Script.Runs ((after (.list id) [] v).run dir) t out) :
    (∃ e, out = .error e ∧ Listing.Broken dir v id t e) ∨
    ∃ m, out = .ok (.answer (jsonObject m)) ∧ Published v id ∧
      Listing.Manifest dir v id t m ∧ Probe.Walk dir t := by
  unfold after at run
  rcases Probe.split_any run with ⟨e,rfl,failed⟩ | ⟨bytes,_,_,rfl,read,done⟩
  · rcases Probe.split_any failed with ⟨_,same,fail⟩ | ⟨_,_,_,_,_,endRun⟩
    · cases same; exact .inl ⟨_,rfl,Listing.failed fail⟩
    · cases endRun
  · cases done
    rw [List.append_nil]
    obtain ⟨m,_,_,rfl,got,last⟩ := Probe.split_run read
    cases last
    rw [List.append_nil]
    have h := Listing.listed got
    obtain ⟨_,_,_,_,rfl,root,groups,_⟩ := Listing.listed got
    refine .inr ⟨m,rfl,?_,h,root.walk.join groups.walk⟩
    cases root with | read pub _ => exact known pub

def Read (path id q : String) (t : Trace) (dir : UInt32) (v : View)
    (work : Trace) (bytes : Bytes) :=
  Success (.cat id q) path t dir v [] work (.answer bytes) bytes ∧
  Published v id ∧ Lookup.Looked dir [] v.log id q work (.ok bytes) ∧ Probe.Walk dir work ∧
  (∀ f, Probe.Stable dir f work → Contents.readFile f id q = some (some bytes))

theorem cat (which : route args = some (path,Command.words (.cat id q)))
    (ok : Script.Runs (choose args) t 0) : ∃ dir v work bytes, Read path id q t dir v work bytes := by
  obtain ⟨d,v,data,work,act,bytes,h⟩ := success rfl which ok
  have ⟨_,_,_,_,_,_,_,_,stdin,_,_,_,_,run,done,_⟩ := h
  have emp : data = [] := stdin.1
  subst data
  rcases cat_case run with ⟨_,bad,_⟩ | ⟨_,same,pub,looked⟩
  · contradiction
  · cases same; cases done
    exact ⟨_,_,_,_,h,pub,looked,looked.walk,fun _ => Contents.observed looked⟩

theorem readback {f} (tree : TreeBacked f id) (q : String) :
    ∃ value, Contents.readFile f id q = some value ∧
      (∀ args path t, route args = some (path,Command.words (.cat id q)) →
       Script.Runs (choose args) t 0 → ∃ dir v work bytes, Read path id q t dir v work bytes ∧
         ∀ g, Extends f g → Probe.Stable dir g work → value = some bytes) ∧
      ∀ g, Extends f g → Contents.readFile g id q = some value := by
  obtain ⟨value,atDisk,kept⟩ := Contents.retained tree q
  refine ⟨value,atDisk,?_,kept⟩
  intro args path t which ok
  obtain ⟨dir,v,work,bytes,read⟩ := cat which ok
  refine ⟨_,_,_,_,read,?_⟩
  intro g grow stable
  exact Option.some.inj ((kept g grow).symm.trans (read.2.2.2.2 g stable))

theorem list (which : route args = some (path,Command.words (.list id)))
    (ok : Script.Runs (choose args) t 0) :
    ∃ dir v work m, Success (.list id) path t dir v [] work (.answer (jsonObject m)) (jsonObject m) ∧
      Published v id ∧ Listing.Manifest dir v id work m ∧ Probe.Walk dir work ∧
      ∀ f, Probe.Stable dir f work → Listing.Exact f id m := by
  obtain ⟨d,v,data,work,act,bytes,h⟩ := success rfl which ok
  have ⟨_,_,_,_,_,_,_,_,stdin,_,_,_,_,run,done,_⟩ := h
  have emp : data = [] := stdin.1
  subst data
  rcases list_case run with ⟨_,bad,_⟩ | ⟨_,same,pub,manifest,walk⟩
  · contradiction
  · cases same; cases done
    exact ⟨_,_,_,_,h,pub,manifest,walk,fun _ => manifest.exact⟩

end Tig.Existing
