import EarlierLinks
import Prefixes

namespace Tig.Numbered.Grant
open Graph Dictionary

def part (tag : String) (items : Entries) : Permit.Layout :=
  ⟨bucket items,2,slotNumber tag,items.map fun e => (pathSlot e.1,1,0)⟩

-- The raw bucket admitted by readBucket is the very encoding of
-- these entries, with the slot obtained independently from the first path.
theorem bucket_info (a : Dictionary) {tag items}
    (ok : readBucket (bucket items) tag = .ok items) :
    a.decode (bucket items) = ⟨2,slotNumber tag,(0,0),a.children pathSlot items⟩ := by
  obtain ⟨_,_,ne,aligned⟩ := bucket_inverse ok
  have read : readPairs false "" (pairs items) ((pairs items).length+1) = .ok items := by
    unfold readBucket at ok
    rw [bucket,tag_exact] at ok
    cases h : readPairs false "" (pairs items) ((pairs items).length+1) with
    | error => simp [Bind.bind,Except.bind,h] at ok
    | ok xs =>
      simp [Bind.bind,Except.bind,h,pure,Except.pure] at ok
      split at ok
      · contradiction
      split at ok
      · contradiction
      cases ok
      rfl
  rw [decode]
  cases snap : readSnapshot (bucket items) with
  | ok s =>
    have bad := (wrong_shapes items tag).2.2
    rw [snap] at bad
    contradiction
  | error =>
    have first : strip "bucket" (bucket items) = .ok (pairs items) := tag_exact _ _
    simp only [first,read]
    cases items with
    | nil => contradiction
    | cons x xs => rw [bucketInfo,← slot_number,aligned x (.head _)]

theorem file_edges {a : Dictionary} {f g db} {items : Entries}
    (grow : Extends f g) (backed : Layers.Backed (a.available f) db)
    (live : Live a f db) (names : ∀ p ∈ items, a.Leaf g p.2)
    (present : ∀ p ∈ items, BlobBacked f p.2) :
    (a.children pathSlot items).map (Graph.read (a.codec g) db) =
      items.map (fun p => (pathSlot p.1,1,0)) := by
  rw [children,List.map_map]
  apply List.map_congr_left
  intro p h
  obtain ⟨_,src⟩ := names p h
  obtain ⟨bytes,obj⟩ := present p h
  have file : a.Source f p.2 (tagged "blob" bytes) := ⟨src.1,obj.2.1,disk_only obj⟩
  have leaf : a.Leaf f p.2 := ⟨bytes,file⟩
  have value := (backed _ (live _ leaf)).1
  simp [Graph.read,kind,value,(file.realize grow).1,codec,leaf.info grow]

theorem matches_part {a : Dictionary} {dir f g b t tag items db}
    (checked : Probe.Children dir b Probe.blobs items t none) (stable : Probe.Stable dir f t)
    (grow : Extends (overlay f b) g) (limit : BoundedObjects g)
    (backed : Layers.Backed (a.available (overlay f b)) db) (live : Live a (overlay f b) db)
    (branch : a.Branch g (tag,address (bucket items)))
    (file : g (address (bucket items)) = some (bucket items)) :
    Matches a g db (part tag items) := by
  obtain ⟨other,obj,parse,_,all⟩ := branch
  have same := bucket_equal utf8_injective (Option.some.inj (file.symm.trans obj.2.2))
    (limit _ _ (address_valid _) file)
  subst other
  have present : ∀ p ∈ items, BlobBacked (overlay f b) p.2 := by
    simpa using Probe.blob_links checked stable (Extends.refl _) (rest := []) (by simp)
  have links := file_edges grow backed live (fun p h => (all p h).2) present
  simp only [Matches,part,bucket_info a parse,links,and_self]

def Present (a : Dictionary) (db : Db) (id : String) := db (a.code id) = a.code id

-- The trace fixes the sequence of trials, including reuse. Only the
-- projected database may depend on the interpretation of storage.
theorem staged_slots {dir tree b dirty t final last}
    (saved : Probe.Saved dir tree b dirty t final last) :
    ∃ xs, Trial.Series dir b xs last ∧ (xs.flatMap Trial.calls).Sublist t ∧
      xs.map Trial.raw = (Permit.slots dirty).map Permit.Layout.raw ∧
      ∀ {a : Dictionary} {f g base prior db}, Probe.Stable dir f t →
        Extends (overlay f last) g → BoundedObjects g →
        Probe.Outputs (fun tag _ id => a.Branch g (tag,id)) dirty →
        Prefix a f g base b prior db →
        ∃ new, Prefix a f g base last
          (prior ++ List.zipWith (Permit.ofTrial a) xs (Permit.slots dirty)) new ∧
          Grows db new ∧ Probe.Outputs (fun _ _ id => Present a new id) dirty := by
  induction saved with
  | nil =>
    refine ⟨[],.nil _,List.nil_sublist _,rfl,?_⟩
    intro a f g base prior db _ _ _ _ old
    exact ⟨db,by simpa using old,fun _ _ => rfl,by simp [Probe.Outputs]⟩
  | erase _ ih =>
    obtain ⟨xs,steps,calls,same,applySlots⟩ := ih
    refine ⟨xs,steps,calls,same,?_⟩
    intro a f g base prior db stable grow limit complete old
    obtain ⟨new,made,ext,seen⟩ := applySlots stable grow limit (Probe.Outputs.erase.mp complete) old
    exact ⟨new,made,ext,Probe.Outputs.erase.mpr seen⟩
  | @put tree b tag items rest checks calls tail key after final last ne checked ran more ih =>
    have hash : key = address (bucket items) := (Trial.proposed ran).1
    subst key
    let x : Trial := ⟨b,bucket items,address (bucket items),calls,after⟩
    obtain ⟨xs,steps,sub,same,applySlots⟩ := ih
    have slots : Permit.slots ((tag,items)::rest) = part tag items :: Permit.slots rest := by
      simp [Permit.slots,part,ne]
    rw [slots]
    refine ⟨x::xs,.cons ran steps,?_,?_,?_⟩
    · exact ((List.Sublist.refl calls).append sub).trans (List.sublist_append_right _ _)
    · rw [List.map_cons,List.map_cons,same]; rfl
    intro a f g base prior db stable grow limit complete old
    obtain ⟨first,later⟩ := stable.split checked.walk ((Probe.walk ran).join more.stage.1)
    obtain ⟨now,later⟩ := later.split (Probe.walk ran) more.stage.1
    obtain ⟨fresh,keep,hit⟩ := now.reserve old.fresh ran
    have finish := (more.stage.2 f later fresh).2.trans grow
    obtain ⟨branch,others⟩ := (Probe.Outputs.cons ne).mp complete
    have layout := matches_part checked first (keep.trans finish) limit old.backed old.live
      branch (finish _ _ (address_valid _) hit)
    obtain ⟨_,obj,_⟩ := branch
    obtain ⟨bound,step⟩ := advance (x := x) ran obj.1 now finish old rfl layout
    obtain ⟨new,made,ext,seen⟩ := applySlots later grow limit others step
    refine ⟨new,?_,?_,(Probe.Outputs.cons ne).mpr ⟨?_,seen⟩⟩
    · simpa only [List.append_assoc,List.singleton_append,List.zipWith_cons_cons] using made
    · intro i nz
      have priorHit : next a g db x.key i = db i := Graph.extend _ _ _ _ _ nz
      exact (ext i (priorHit.symm ▸ nz)).trans priorHit
    · have nz := (obj.realize (Extends.refl g)).1
      exact (ext _ (bound.symm ▸ nz)).trans bound

end Tig.Numbered.Grant
