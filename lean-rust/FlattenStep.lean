import ManifestExact

namespace Tig.Listing
open Numbered PathEffects

-- The numeric reader admits both cases. Lowercase hex is required for
-- equality of keys, as opposed to equality of their numeric indices.
private def digit (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 65 ≤ b && b ≤ 70 then some (b.toNat - 55)
  else if 97 ≤ b && b ≤ 102 then some (b.toNat - 87)
  else none

private def encode (n : Nat) := (if n < 10 then 48+n else 87+n).toUInt8

set_option maxRecDepth 4096 in
private theorem canonical {b} (ok : LogCodec.allowed false b = true) :
    ∃ n, digit b = some n ∧ n < 16 ∧ encode n = b := by
  have check : ∀ i : Fin 256, LogCodec.allowed false i.val.toUInt8 = true →
      let n := (digit i.val.toUInt8).getD 0
      digit i.val.toUInt8 = some n ∧ n < 16 ∧ encode n = i.val.toUInt8 := by decide
  exact ⟨_,by simpa using check ⟨b.toNat,b.toNat_lt⟩ (by simpa using ok)⟩

set_option maxRecDepth 4096 in
theorem unique_tag {key : Bytes} (q : Bytes)
    (valid : key.all (LogCodec.allowed false) = true)
    (same : Slots.parse key = some (Slots.position q)) : utf8 (Slots.tag q) = key := by
  match key with
  | [] | [_] | _::_::_::_ => contradiction
  | [a,b] =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    obtain ⟨hi,left,_,aEq⟩ := canonical valid.1
    obtain ⟨lo,right,small,bEq⟩ := canonical valid.2.1
    change (digit a).bind (fun x => (digit b).map (fun y => x * 16 + y)) = _ at same
    simp only [left,right,Option.bind_some,Option.map_some,Option.some.injEq] at same
    have spell : ∀ i : Fin 256, utf8 (String.mk (byteHex i.val.toUInt8)) =
        [encode (i.val / 16), encode (i.val % 16)] := by decide
    have width := SHA.width q
    unfold Slots.tag
    unfold Slots.position at same
    cases h : SHA.digest q with
    | nil => simp [h] at width
    | cons x xs =>
      rw [h] at same
      change hi * 16 + lo = x.toNat at same
      have spelled : utf8 (String.mk (byteHex x)) = [encode (x.toNat / 16), encode (x.toNat % 16)] :=
        by simpa using spell ⟨x.toNat,x.toNat_lt⟩
      change utf8 (String.mk (byteHex x)) = _
      rw [spelled,show x.toNat / 16 = hi by omega,show x.toNat % 16 = lo by omega,aEq,bEq]

theorem placement {key raw m q id} (valid : key.all (LogCodec.allowed false) = true)
    (checked : Realize.validate raw key = some m) (hit : m.lookup q = some id) :
    utf8 (slot q) = key := by
  obtain ⟨_,n,parsed,aligned⟩ := Realize.validated checked
  rw [← (Slots.compiled q).1]
  exact unique_tag _ valid (parsed.trans (congrArg some (aligned _ (lookup_member hit)).symm))

def overlay (prior : Option String) : Option String → Option String
  | none => prior
  | some id => some id

def answer (f : Probe.Files) (q : String) (rest : Entries) (prior : Option String) :=
  (Query.contents f (slot q) (rest.lookup (slot q))).map fun m => overlay prior (m.lookup q)

theorem start (f q tree) : answer f q tree none = Query.get f tree q := by
  unfold answer Query.get
  cases Query.contents f (slot q) (tree.lookup (slot q)) with
  | none => rfl
  | some m => simp only [Option.map_some]; cases m.lookup q <;> rfl

private theorem passed {key} {rest : Entries} (later : ∀ p ∈ rest, key < p.1) :
    rest.lookup key = none :=
  List.lookup_eq_none_iff.mpr fun p mem => bne_iff_ne.mpr (String.ne_of_lt (later p mem))

theorem consume {f : Probe.Files} {raw k id m rest} (q prior)
    (later : ∀ p ∈ (rest : Entries), k < p.1)
    (file : f id = some raw) (hash : address raw = id)
    (checked : readBucket raw k = .ok m) :
    answer f q rest (overlay prior (m.lookup q)) = answer f q ((k,id)::rest) prior := by
  by_cases eq : slot q = k
  · subst k
    simp [answer,passed later,Query.contents,file,hash,checked,Except.toOption,overlay]
  · have miss : m.lookup q = none := by
      cases h : m.lookup q with
      | none => rfl
      | some x => exact False.elim (eq (Query.placement checked h))
    simp [answer,miss,overlay,List.lookup,beq_eq_false_iff_ne.mpr eq]

def extend (acc m : Entries) := m.foldl (fun xs p => alter xs p.1 (some p.2)) acc

theorem add {acc m} (ok : Query.Shape false acc) (good : Query.Shape false m) :
    Query.Shape false (extend acc m) ∧
    ∀ q, (extend acc m).lookup q = overlay (acc.lookup q) (m.lookup q) := by
  induction m generalizing acc with
  | nil => exact ⟨ok,fun _ => rfl⟩
  | cons p rest ih =>
    obtain ⟨k,id⟩ := p
    obtain ⟨later,sorted⟩ := List.pairwise_cons.mp good.1
    obtain ⟨field,fields⟩ := List.forall_mem_cons.mp good.2
    have next : Query.Shape false (alter acc k (some id)) := by
      refine ⟨sorted_alter ok.1 _ _,?_⟩
      intro entry mem
      rcases List.mem_cons.mp (List.mem_mergeSort.mp mem) with rfl | old
      · exact field
      · exact ok.2 _ (List.mem_filter.mp old).1
    obtain ⟨shape,values⟩ := ih next ⟨sorted,fields⟩
    refine ⟨shape,fun q => (values q).trans ?_⟩
    rw [one_edit ok.1]
    by_cases same : q = k
    · subst q
      have miss : rest.lookup k = none := passed later
      simp [miss,overlay]
    · simp [same,List.lookup,beq_eq_false_iff_ne.mpr same]

-- The executable accumulates decoded groups, then sorts their
-- concatenation once. Evaluate the reference incremental insertion
-- invariant on exactly the prefixes extracted from that run.
theorem scan {dir tree t groups f rest} (h : Checked dir tree t groups)
    (stable : Probe.Stable dir f t) (shape : Query.Shape true (tree ++ rest)) :
    Query.Shape true rest ∧ Query.Shape false (groups.foldl extend []) ∧
    (Query.Linked f rest → Query.Linked f (tree ++ rest)) ∧
    ∀ q, answer f q rest ((groups.foldl extend []).lookup q) = Query.get f (tree ++ rest) q := by
  induction h generalizing rest with
  | start =>
    rw [List.nil_append] at shape ⊢
    exact ⟨shape,⟨.nil,by simp⟩,fun links => links,fun q => start f q rest⟩
  | @add xs _ prior k id _ _ items past read kids ih =>
    rw [List.append_assoc,List.singleton_append] at shape ⊢
    obtain ⟨left,right⟩ := stable.split past.walk (read.walk.join kids.walk)
    obtain ⟨first,last⟩ := right.split read.walk kids.walk
    obtain ⟨r,acc,links,equal⟩ := ih left shape
    obtain ⟨later,sorted⟩ := List.pairwise_cons.mp r.1
    obtain ⟨raw,hit,parse⟩ := Scan.decoded read
    have obj := hit.observed first
    obtain ⟨valid,values⟩ := add acc (Query.bucket_shape parse)
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨⟨sorted,(List.forall_mem_cons.mp r.2).2⟩,valid,?_,?_⟩
    · intro suffix
      apply links
      intro edge inside
      rcases List.mem_cons.mp inside with rfl | old
      case inr => exact suffix edge old
      obtain ⟨rfl,_,ne,aligned⟩ := bucket_inverse parse
      refine ⟨items,obj,parse,ne,fun p mem => ⟨aligned p mem,?_⟩⟩
      obtain ⟨_,bytes,file,ok⟩ := kids.links last (g := f) (.refl f) p mem
      exact ⟨bytes,tag_sound ok ▸ file⟩
    · intro q
      rw [values,consume q _ later (disk_only obj) obj.2.1 parse]
      exact equal q

theorem same_result {dir v id t m f} (h : Manifest dir v id t m)
    (stable : Probe.Stable dir f t) :
    ∃ groups s x y, t = x ++ y ∧ Lookup.Root dir [] v.log id x (.ok s) ∧
      Checked dir s.tree y groups ∧ m = sortedByKey groups.flatten ∧
      ∀ q, (groups.foldl extend []).lookup q = m.lookup q := by
  have exactMap := (h.exact stable).2.2
  obtain ⟨s,x,y,groups,rfl,root,groupsOk,rfl⟩ := h
  refine ⟨groups,s,x,y,rfl,root,groupsOk,rfl,?_⟩
  obtain ⟨left,right⟩ := stable.split root.walk groupsOk.walk
  cases root with
  | read _ read =>
    obtain ⟨_,hit,parse⟩ := Scan.decoded read
    have shape := Query.root_shape parse
    have file := hit.observed left
    intro q
    have same := exactMap q
    rw [Query.by_id (disk_only file) file.2.1 parse] at same
    have result := (scan (rest := []) groupsOk right (by simpa using shape)).2.2.2 q
    rw [List.append_nil,same] at result
    exact Option.some.inj result

end Tig.Listing
