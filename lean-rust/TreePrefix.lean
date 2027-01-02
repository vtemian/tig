import SlotPrefix

namespace Tig.Numbered.Grant
open Graph Dictionary

def tip (s : Snapshot) : Permit.Layout :=
  ⟨snapshot s,3,0,s.tree.map fun e => (slotNumber e.1,2,slotNumber e.1)⟩

theorem inherited {a : Dictionary} {f g e rs db} (branch : a.Branch f e)
    (grow : Extends f g) (kept : Grows (Layers.index (a.available f) (a.codec g) rs) db) :
    Present a db e.2 := by
  obtain ⟨part,nz⟩ := branch.indexed grow
  have indexed := (Layers.keep_parts _ _ rs _ (part.symm ▸ nz)).trans part
  exact (kept _ (indexed.symm ▸ nz)).trans indexed

theorem matches_tip {a : Dictionary} {g db s}
    (read : readSnapshot (snapshot s) = .ok s)
    (complete : ∀ e ∈ s.tree, a.Branch g e) (listed : ∀ e ∈ s.tree, Present a db e.2) :
    Matches a g db (tip s) := by
  have decoded : a.decode (snapshot s) = a.snapshotInfo s := by rw [decode,read]
  simp only [Matches,tip,decoded,snapshotInfo,children,List.map_map,true_and]
  apply List.map_congr_left
  intro e h
  have eq : db (a.code e.2) = a.code e.2 := listed e h
  obtain ⟨_,_,info,_⟩ := (complete e h).info (Extends.refl _)
  obtain ⟨_,file,_⟩ := complete e h
  have nz := (file.realize (Extends.refl _)).1
  simp [Graph.read,kind,eq,nz,codec,info]

-- The root read by the CLI and the one in the finite dictionary are
-- the same decode, even if the name also appeared in an earlier row.
theorem read_root {a : Dictionary} {dir f b key t s}
    (named : a.Root (overlay f b) key)
    (loaded : Probe.Decoded dir b key readSnapshot t (.ok s))
    (stable : Probe.Stable dir f t) : ∀ e ∈ s.tree, a.Branch (overlay f b) e := by
  obtain ⟨_,src,parsed,children⟩ := named
  obtain ⟨_,got,_,check⟩ := loaded.success
  cases Option.some.inj ((stable.probe got).symm.trans src.2.2)
  cases Except.ok.inj (check.symm.trans parsed)
  exact children

theorem root_bytes {a : Dictionary} {g key s} (named : a.Root g key)
    (bytes : g key = some (snapshot s)) (limit : BoundedObjects g) :
    readSnapshot (snapshot s) = .ok s ∧ ∀ e ∈ s.tree, a.Branch g e := by
  obtain ⟨_,src,parsed,children⟩ := named
  have same := snapshot_equal utf8_injective (Option.some.inj (bytes.symm.trans src.2.2))
    (limit _ _ (src.2.1 ▸ address_valid _) bytes)
  cases same
  exact ⟨parsed,children⟩

theorem combine {xs : List Trial} {ms : List Permit.Layout}
    (same : xs.map Trial.raw = ms.map Permit.Layout.raw) (a : Dictionary) (ys ns) :
    List.zipWith (Permit.ofTrial a) (xs ++ ys) (ms ++ ns) =
      List.zipWith (Permit.ofTrial a) xs ms ++ List.zipWith (Permit.ofTrial a) ys ns := by
  induction xs generalizing ms with
  | nil => cases ms <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      simp only [List.cons_append,List.zipWith_cons_cons,ih (List.cons.inj same).2]

-- Retain the dirty buckets and the actual sorted snapshot together.
-- The byte equation uses only the reads in this edit, with no bound
-- on the final image and no assumption about digest injectivity.
def Material (dir : UInt32) (id other : String) (b : Batch) (changes : Changes)
    (t : Trace) (p : Proposal) (dirty : Dirty) (tree : Entries) :=
  ∃ root loaded cache inputs staged more checks calls final,
    t = loaded ++ (inputs ++ (staged ++ (checks ++ (calls ++ final)))) ∧
    Probe.Decoded dir [] id readSnapshot loaded (.ok root) ∧
    Probe.Prefetched dir b root.tree [] changes inputs cache ∧
    rebuild root.tree cache changes = .ok dirty ∧
    Probe.Saved dir root.tree b dirty staged tree more ∧
    Probe.Children dir more Probe.buckets (sortedByKey tree) checks none ∧
    Trial.Ran dir ⟨more,snapshot ⟨id,other,sortedByKey tree⟩,p.row.next,calls,p.batch⟩ ∧
    Probe.Decoded dir p.batch p.row.next readSnapshot final (.ok p.target)

-- The graph at the entry to the edit may already include staged blobs.
-- Resolve every child against that prefix or a subsequent bucket write
-- before adding the snapshot itself.
theorem edit {dir v id other b changes t p}
    (built : Probe.Built dir v id other b changes t p) :
    ∃ dirty tree xs, Aligned dirty ∧
      let target : Snapshot := ⟨id,other,sortedByKey tree⟩
      let layouts := Permit.slots dirty ++ [tip target]
      address (snapshot target) = p.row.next ∧
      Material dir id other b changes t p dirty tree ∧
      Trial.Series dir b xs p.batch ∧ (xs.flatMap Trial.calls).Sublist t ∧
      xs.map Trial.raw = layouts.map Permit.Layout.raw ∧
      ∀ {a : Dictionary} {f g rs prior db}, a.Root f id → a.Root g p.row.next →
        Probe.Stable dir f t → Extends (overlay f p.batch) g → BoundedObjects g →
        Prefix a f g (Layers.index (a.available f) (a.codec g) rs) b prior db →
        target = p.target ∧ ∃ new,
          Prefix a f g (Layers.index (a.available f) (a.codec g) rs) p.batch
            (prior ++ List.zipWith (Permit.ofTrial a) xs layouts) new ∧
          Present a new p.row.next := by
  obtain ⟨root,l,cache,i,dirty,s,tree,more,c,x,r,_,rfl,loaded,inputs,rebuilt,saved,checks,ran,last⟩ := built
  let target : Snapshot := ⟨id,other,sortedByKey tree⟩
  let row : Trial := ⟨more,snapshot target,p.row.next,x,p.batch⟩
  have attempt : Trial.Ran dir row := ran
  have hash : p.row.next = address (snapshot target) := (Trial.proposed ran).1
  obtain ⟨xs,steps,sub,raws,applySlots⟩ := staged_slots saved
  refine ⟨dirty,tree,xs ++ [row],rebuilt_slots rebuilt,hash.symm,
    ⟨root,l,cache,i,s,more,c,x,r,rfl,loaded,inputs,rebuilt,saved,checks,ran,last⟩,
    steps.join (.cons ran (.nil _)),?_,?_,?_⟩
  · have right : x.Sublist (c ++ (x ++ r)) :=
      (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    simp only [List.flatMap_append,List.flatMap_singleton,row]
    exact ((sub.append right).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)
  · rw [List.map_append,List.map_append,raws]; rfl
  intro a f g rs prior db before after stable grow limit old
  have ending := (Probe.walk ran).join last.walk
  have scanning := checks.walk.join ending
  have storing := saved.stage.1.join scanning
  obtain ⟨first,remaining⟩ := stable.split loaded.walk (inputs.walk.join storing)
  obtain ⟨_,endChecks⟩ := remaining.split inputs.walk storing
  obtain ⟨staged,rest⟩ := endChecks.split saved.stage.1 scanning
  obtain ⟨now,final⟩ := (rest.split checks.walk ending).2.split (Probe.walk ran) last.walk
  have initial := read_root (b := []) before loaded first
  obtain ⟨fresh,keep⟩ := saved.stage.2 f staged old.fresh
  obtain ⟨_,added,hit⟩ := now.reserve fresh ran
  have finish := added.trans grow
  have whole := (old.fresh.preserves (List.Subset.refl _)).trans (keep.trans finish)
  have file := grow _ _ (hash.symm ▸ address_valid _) hit
  obtain ⟨parsed,complete⟩ := root_bytes (s := target) after file limit
  have same : target = p.target := by
    obtain ⟨raw,got,_,ok⟩ := last.success
    have eq : raw = snapshot target := Option.some.inj ((final.probe got).symm.trans hit)
    rw [eq] at ok
    exact Except.ok.inj (parsed.symm.trans ok)
  have outputs : Probe.Outputs (fun tag _ id => a.Branch g (tag,id)) dirty :=
    fun tag m h ne => complete _ ((Probe.retained rebuilt saved).2 tag m h ne)
  obtain ⟨nextDB,written,_,present⟩ := applySlots staged finish limit outputs old
  have original (e) (mem : e ∈ root.tree) := inherited (initial e mem) whole written.grows
  have all := saved.assembled (P := fun e => Present a nextDB e.2) present original
  have layout := matches_tip (db := nextDB) parsed complete
    (fun e h => all e ((List.mergeSort_perm _ _).mem_iff.mp h))
  obtain ⟨_,src,_⟩ := after
  obtain ⟨bound,done⟩ := advance attempt src.1 now grow written rfl layout
  refine ⟨same,_,?_,bound⟩
  rw [combine raws,← List.append_assoc]
  exact done

end Tig.Numbered.Grant
