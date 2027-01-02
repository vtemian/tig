import Listed
import Renames
import Handoff

namespace Tig

def ParentPair (p : Proposal) (name first second : String) :=
  p.row.name = name ∧ p.row.expected = first ∧
    p.target.first = first ∧ p.target.second = second

-- Every read in a clause is made against the same selected journal and files.
def Consequence (v : View) (p : Proposal) (input : Bytes) (g : Probe.Files) (w : View) :
    Command → Prop
  | .init => p.row = ⟨"main","",address (snapshot {})⟩ ∧ p.target = {}
  | .branch name id => p.row = ⟨name,"",id⟩ ∧ p.batch = []
  | .edit cmd name expected => ParentPair p name expected "" ∧
      ∃ edits, cmd.parse input = .ok edits ∧ ∀ path, ∃ prior,
        Readback g w expected path prior ∧
        Readback g w p.row.next path ((edits.lookup path).getD prior)
  | .merge name expected incoming guard => ParentPair p name expected incoming ∧
      (∀ id, guard = some id → id = p.row.next) ∧
      ∃ shared, (∀ id, Maximal v.log expected incoming id ↔ id = shared) ∧
        ∀ path, ∃ b x y z, Readback g w shared path b ∧ Readback g w expected path x ∧
          Readback g w incoming path y ∧ Readback g w p.row.next path z ∧ mergeData b x y = some z
  | _ => False

private theorem id_fits {f id} (tree : TreeBacked f id) : Fits id := by
  obtain ⟨s,auth,_⟩ := tree
  exact short_strings id (by rw [← auth.2.1,address_length]; decide)

private theorem edit_pair {f v p name first second guard batch changes}
    (ready : Ready f v p) (limit : BoundedObjects (overlay f p.batch))
    (fresh : Fresh f batch) (a : Fits first) (b : Fits second)
    (edit : Probe.inspect f (v.edit name first second guard batch changes) = .ok p) :
    ParentPair p name first second := by
  have size := limit p.row.next (snapshot p.target)
    (ready.target.2.1 ▸ address_valid _) ready.target.1
  simp only [snapshot,tagged,frame,field,List.length_append] at size
  obtain ⟨_,_,ref,expected,_⟩ := edit_fresh fresh edit
  obtain ⟨_,_,_,x,y,_⟩ := edit_origin fresh a b
    ⟨by omega,decoded_utf8 _⟩ ⟨by omega,decoded_utf8 _⟩ edit
  exact ⟨ref,expected,x,y⟩

theorem Prepared.consequence {f input p c v g w}
    (built : Prepared f input p c v) (old : ClosedLog f v.log)
    (limit : BoundedObjects (overlay f p.batch)) (keep : Extends (overlay f p.batch) g)
    (opened : Probe.inspect g openView = .ok w) (later : Runs (installed p) w.log) :
    Consequence v p input g w c := by
  have ready := (built.certified old limit).1
  obtain ⟨more,eq⟩ := later.suffix
  have sub : v.log ⊆ w.log := by
    rw [eq,installed,ready.prior]
    exact fun _ mem => List.mem_append_right _ (.tail _ mem)
  have pub : seen w.log p.row.next = true := by
    rw [eq]
    exact List.any_eq_true.mpr ⟨p.event,List.mem_append_right _ (.head _),by simp [Proposal.event,Row.attach]⟩
  have now {key path data} (h : Probe.inspect g (w.cat key path) = expectedRead data) :
      Readback g w key path data := ⟨h,reports_cat (names_consistent _) opened h⟩
  have prior {key path data} (h : Probe.inspect f (v.cat key path) = expectedRead data) :
      Readback g w key path data := by
    have grow := ready.fresh.preserves (List.Subset.refl _)
    exact now (later_answer old h utf8_injective (limit.prior grow) (grow.trans keep) sub)
  cases built with
  | init ok =>
    obtain ⟨⟨id,b⟩,stage,h⟩ := Probe.sequence ok
    obtain ⟨rfl,_,_,obj⟩ := reserved (.empty _) stage
    obtain ⟨_,row,batch,_,read⟩ := prepare_link h
    rw [batch] at limit
    exact ⟨row,snapshot_equal utf8_injective ((snapshot_link read).1.unique obj)
      ((snapshot_link read).1.flush.size limit)⟩
  | branch _ ok => exact ⟨(prepare_link ok).2.1,fork_shared ok⟩
  | edit _ ok =>
    obtain ⟨_,_,h⟩ := Probe.sequence ok
    obtain ⟨edits,parsed,h⟩ := Probe.sequence h
    rw [Probe.inspect_lift] at parsed
    obtain ⟨⟨_,_⟩,stage,edit⟩ := Probe.sequence h
    obtain ⟨s,root,_⟩ := Probe.sequence edit
    obtain ⟨seenID,auth⟩ := read_parent root
    have tree := old.published seenID
    have pair := edit_pair ready limit (patch_fresh (.empty _) stage).1
      (id_fits tree) (short_strings "" (by decide)) edit
    refine ⟨pair,edits,parsed,?_⟩
    intro path
    cases hit : edits.lookup path with
    | some data =>
      obtain ⟨before,value⟩ := tree.value auth path
      exact ⟨before,prior (value.read auth (.refl _) seenID),
        now (patch_query old ok parsed (EditCommand.distinct parsed)
          (lookup_member hit) utf8_injective limit keep pub)⟩
    | none =>
      have absent : path ∉ edits.map Prod.fst := by
        rintro mem
        obtain ⟨kv,inside,same⟩ := List.mem_map.mp mem
        exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp hit kv inside) same.symm
      obtain ⟨before,a,b⟩ := patch_retains old ok parsed absent utf8_injective limit keep pub
      exact ⟨before,prior a,now b⟩
  | merge _ ok =>
    obtain ⟨_,_,_,_,_,_,_,_,left,right,_,_,edit⟩ := merge_origin ok
    have pair := edit_pair ready limit (.empty _) (id_fits (listing_closed left).2.1)
      (id_fits (listing_closed right).2.1) edit
    obtain ⟨shared,sole,all⟩ := merge_queries old ok utf8_injective limit keep pub
    refine ⟨pair,fun _ h => p.guarded ((merge_fresh ok).2.trans h),shared,sole,?_⟩
    intro path
    obtain ⟨b,x,y,z,qb,qx,qy,merged,answer⟩ := all path
    exact ⟨b,x,y,z,prior qb,prior qx,prior qy,now answer,merged⟩

def Observed (v : View) (p : Proposal) (input : Bytes) (c : Command) (g : Probe.Files) :=
  Authenticated g p.row.next p.target ∧ ∃ w, Probe.inspect g openView = .ok w ∧
    Probe.inspect g recoverPlan = .ok (.answer (jsonObject w.refs)) ∧
    Runs (installed p) w.log ∧ Consequence v p input g w c

-- Stop at the successful journal rename, before the final sync. If a
-- restart selects this version, all later cuts retain its observations.
-- A restart that discards this unsynced journal is deliberately excluded.
theorem visible_restart {f input p c v dir t fd} (durable : Journal)
    (built : Prepared f input p c v) (old : ClosedLog f v.log)
    (limit : BoundedObjects (overlay f p.batch))
    (renamed : Step.Completed dir 0 (visibleSteps p) t fd) :
    let live := (visibleSteps p).foldl (effect p) ⟨durable,v.log⟩
    live = ⟨v.log,installed p⟩ ∧ ∃ objects rest mid, t = objects ++ rest ∧
      Step.Completed dir 0 (objectSteps p.batch) objects mid ∧
      Renames.image f objects = overlay f p.batch ∧
      (live.files (Renames.image f objects)) "journal" = some p.bytes ∧
      Observed v p input c (live.files (Renames.image f objects)) ∧
      ∀ i d l, FileSessions Admitted ⟨live.live,live.live⟩ (Renames.image f objects) i d l →
        ∀ survives g, Extends d g → g "journal" = some (journalBytes (i.crash survives)) →
          Observed v p input c g := by
  obtain ⟨ready,_,cert⟩ := built.certified old limit
  have image := (visible_image p ⟨durable,v.log⟩ ready.fresh.separate).1
  unfold visibleSteps at renamed
  rw [List.append_assoc] at renamed
  obtain ⟨objects,rest,mid,eq,done,_⟩ := Step.cut renamed
  have same := (Renames.installed_objects ready.fresh done).1
  refine ⟨image,objects,rest,mid,eq,done,same,?_⟩
  rw [image,same]
  have observe {g j} (keep : Extends (overlay f p.batch) g) (later : Runs (installed p) j)
      (restart : ∃ w : View, w.log = j ∧ OnDisk g w ∧
        Probe.inspect g recoverPlan = .ok (.answer (jsonObject w.refs))) :
      Observed v p input c g := by
    obtain ⟨w,rfl,disk,answer⟩ := restart
    have opened := open_iff.mpr disk
    exact ⟨keep.auth ready.target,w,opened,answer,later,built.consequence old limit keep opened later⟩
  let live : Image := ⟨v.log,installed p⟩
  have keep := live.keeps (overlay f p.batch)
  refine ⟨by simp [Image.files,p.projection],observe keep (.stop _)
    (cert.restart keep (by simp [Image.files])),?_⟩
  intro i d l later survives g saved file
  have both := continuous later.projects.1 (ack := installed p) ⟨.stop _,.stop _⟩
  have selected : Runs (installed p) (i.crash survives) := by
    cases survives
    · exact both.1
    · exact both.2
  exact observe (later.projects.2.1.trans saved) selected
    (restart_recovery later cert cert survives saved file)

end Tig
