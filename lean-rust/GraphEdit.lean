import Payloads
import WireMaps
import Reach

namespace Tig.GraphEdit
open Probe Numbered.Correspondence Numbered.WireFrame Numbered.WireIndex

def published (id : Bytes) (prior : Bool) (es : List WireEvent) :=
  prior || es.any (fun e => e.next == id)

theorem still_published (id es) : published id true es = true := rfl

theorem previous {q prior id es} (different : prior ≠ id) (tip : lastID q prior es = id) :
    published id false es = true := by
  rw [← Numbered.WireMaps.refs_latest] at tip
  cases h : (Numbered.WireMaps.refs es)[q]? with
  | none => rw [h] at tip; exact False.elim (different tip)
  | some x =>
    rw [h] at tip
    change x = id at tip
    subst x
    simpa [published,List.any_eq_true,Listed] using Numbered.WireMaps.is_target h

theorem listed (rows : List Row) (id : String) :
    published (utf8 id) false (written rows).reverse = true ↔ ∃ r ∈ rows, r.next = id := by
  simp only [published,written,List.any_reverse,Bool.false_or]
  suffices ∀ xs : List Row, (Numbered.Correspondence.sequence xs).any (fun e => e.next == utf8 id) = true ↔
      ∃ r ∈ xs, r.next = id by simpa using this rows.reverse
  intro xs
  induction xs with
  | nil => simp [Numbered.Correspondence.sequence]
  | cons r rs ih =>
    have eq : utf8 r.next = utf8 id ↔ r.next = id := ⟨fun h => utf8_injective h,congrArg utf8⟩
    simp only [Numbered.Correspondence.sequence,List.any_cons,Bool.or_eq_true,beq_iff_eq,ih]
    simp [event,eq]

def Pair (f : Files) (id first second : String) :=
  ∃ tree, Authenticated f id ⟨first,second,tree⟩

theorem keep_pair {f g id first second} (grow : Extends f g) (pair : Pair f id first second) :
    Pair g id first second := by
  obtain ⟨tree,auth⟩ := pair
  exact ⟨tree,grow.auth auth⟩

variable {dir : UInt32} {f g : Files} {v : View} {id other : String} {b : Batch}
  {changes : Changes} {t : Trace} {p : Proposal}

-- Expose the authenticated old tree and the submitted new tree together.
-- The latter is recovered from the actual bytes of the last reservation.
theorem references (built : Built dir v id other b changes t p)
    (stable : Stable dir f t) (fresh : Fresh f b) (old : TreeBacked f id)
    (grow : Extends (overlay f p.batch) g) (limit : BoundedObjects g) :
    ∃ src tree, Authenticated f id src ∧ Query.Shape true src.tree ∧ Query.Linked f src.tree ∧
      p.target = ⟨id,other,tree⟩ ∧ Authenticated g p.row.next p.target ∧
      Query.Linked g tree ∧ BuiltValues.Changed f src.tree changes g tree := by
  obtain ⟨root,l,_,i,dirty,s,tree,more,c,x,r,_,rfl,loaded,inputs,rebuilt,saved,checks,ran,last⟩ := built
  let target : Snapshot := ⟨id,other,sortedByKey tree⟩
  have ending := (Probe.walk ran).join last.walk
  have scanning := checks.walk.join ending
  have storing := saved.stage.1.join scanning
  obtain ⟨first,remaining⟩ := stable.split loaded.walk (inputs.walk.join storing)
  obtain ⟨prefetch,endChecks⟩ := remaining.split inputs.walk storing
  obtain ⟨staged,rest⟩ := endChecks.split saved.stage.1 scanning
  obtain ⟨children,finish⟩ := rest.split checks.walk ending
  obtain ⟨now,final⟩ := finish.split (Probe.walk ran) last.walk
  obtain ⟨valid,keep⟩ := saved.stage.2 f staged fresh
  obtain ⟨_,added,hit⟩ := now.reserve valid ran
  have later := added.trans grow
  have total := (fresh.preserves (List.Subset.refl _)).trans (keep.trans later)
  obtain ⟨src,auth,edges⟩ := old
  obtain ⟨_,got,_,parse⟩ := loaded.success
  cases Option.some.inj ((first.probe got).symm.trans auth.1)
  cases Except.ok.inj (parse.symm.trans auth.2.2)
  have shape := Query.root_shape auth.2.2
  have cache := inputs.inputs prefetch (keep.trans later) (by simp)
  have out := saved.outputs staged fresh later limit (rest := []) (by simp [Outputs])
  rw [List.append_nil] at out
  have links := saved.assembled (linked out) (fun e h => inherited (total.bucket (edges e h)))
  have checked := bucket_links checks children later (rest := []) (by simp)
  rw [List.append_nil] at checked
  have all := combine checked (fun e h => links e ((List.mergeSort_perm _ _).mem_iff.mp h))
  have effect := BuiltValues.assembled shape.1 edges total cache rebuilt saved out all
  obtain ⟨_,lastRead,digest,decoded⟩ := last.success
  rw [(snapshot_inverse decoded).1] at lastRead digest decoded
  have stored := grow _ _ lastRead.valid (final.probe lastRead)
  have equal := Option.some.inj ((final.probe lastRead).symm.trans hit)
  have parents : p.target = target :=
    snapshot_equal utf8_injective equal (limit _ _ lastRead.valid stored)
  exact ⟨_,_,auth,shape,edges,parents,⟨stored,digest,decoded⟩,all,effect⟩

def InstalledEdit (f g : Files) (rows : List Row) (id other : String) (changes : Changes)
    (row : Row) :=
  Continuity.Closed g (rows ++ [row]) ∧ Payloads.Edits f g id changes row.next ∧
    Pair g row.next id other

-- Any later image honoring the entire pending batch suffices.
theorem publication {rows name before} (valid : hexWord 64 id = true)
    (tip : lastID name [] (written rows).reverse = utf8 id)
    (earlier : Stage dir before [] b) (built : Built dir v id other b changes t p)
    (stable : Stable dir f (before ++ t)) (grow : Extends (overlay f p.batch) g)
    (limit : BoundedObjects g) (closed : Continuity.Closed f rows) :
    InstalledEdit f g rows id other changes p.row := by
  have ne : [] ≠ utf8 id := by
    intro eq
    have same : "" = id := utf8_injective eq
    simp [← same,hexWord] at valid
  obtain ⟨r,inLog,eq⟩ := (listed rows id).mp (previous ne tip)
  have old := closed r inLog
  rw [eq] at old
  obtain ⟨_,_,_,split,steps,target⟩ := built.edit
  have stage : Stage dir t b p.batch := split.symm ▸ steps.1.then_stage (.unchanged target.walk)
  obtain ⟨start,rest⟩ := stable.split earlier.1 stage.1
  obtain ⟨fresh,first⟩ := earlier.2 f start (Fresh.empty _)
  have keep : Extends f g := first.trans ((stage.2 f rest fresh).2.trans grow)
  obtain ⟨src,tree,auth,_,_,parents,stored,all,changed⟩ :=
    references built rest fresh old grow limit
  have next : Authenticated g p.row.next ⟨id,other,tree⟩ := parents ▸ stored
  refine ⟨Scan.append (closed.grow keep) ⟨_,next,all⟩,?_,tree,next⟩
  intro q
  rw [Query.by_id auth.1 auth.2.1 auth.2.2,Query.by_id next.1 next.2.1 next.2.2]
  exact changed q

theorem installed {rows name before tmp ops last} (valid : hexWord 64 id = true)
    (tip : lastID name [] (written rows).reverse = utf8 id)
    (earlier : Stage dir before [] b) (built : Built dir v id other b changes t p)
    (done : Step.Completed dir tmp (objectSteps p.batch) ops last)
    (stable : Stable dir f (before ++ t)) (limit : BoundedObjects (Renames.image f ops))
    (closed : Continuity.Closed f rows) :
    InstalledEdit f (Renames.image f ops) rows id other changes p.row := by
  apply publication valid tip earlier built stable _ limit closed
  obtain ⟨_,_,_,split,steps,target⟩ := built.edit
  rw [split] at stable
  rw [← List.append_assoc] at stable
  have exactImage := ((submitted (earlier.prepare steps) target done).1 f stable).2.1
  rw [exactImage]
  exact Extends.refl _

end Tig.GraphEdit
