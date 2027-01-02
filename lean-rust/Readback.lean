import FreshView
import Links

namespace Tig

-- Only object names are immutable. In particular, replacing "journal"
-- between two opens does not violate this relation.
def Extends (f g : Probe.Files) :=
  ∀ key data, hexWord 64 key = true → f key = some data → g key = some data

theorem Extends.refl (f) : Extends f f := fun _ _ _ h => h

theorem Extends.trans {f g h} (a : Extends f g) (b : Extends g h) : Extends f h :=
  fun key bytes valid old => b key bytes valid (a key bytes valid old)

theorem Fresh.preserves {f batch kept} (fresh : Fresh f batch) (cut : kept ⊆ batch) :
    Extends f (overlay f kept) := fun _ _ _ old => keep_old fresh old cut

theorem Extends.backed {f g key bytes} (h : Extends f g) (old : Backed f [] key bytes) :
    Backed g [] key bytes :=
  ⟨old.1,old.2.1,.inr ⟨rfl,h _ _ old.1 (disk_only old)⟩⟩

theorem Extends.auth {f g key s} (h : Extends f g) (old : Authenticated f key s) :
    Authenticated g key s := ⟨h _ _ (old.2.1 ▸ address_valid _) old.1,old.2⟩

theorem Extends.bucket {f g edge} (h : Extends f g) (old : BucketBacked f edge) :
    BucketBacked g edge := by
  obtain ⟨items,obj,parse,ne,all⟩ := old
  refine ⟨items,h.backed obj,parse,ne,?_⟩
  intro item mem
  obtain ⟨tag,data,read⟩ := all item mem
  exact ⟨tag,data,h.backed read⟩

theorem Extends.tree {f g key} (h : Extends f g) (old : TreeBacked f key) :
    TreeBacked g key := by
  obtain ⟨s,a,edges⟩ := old
  exact ⟨s,h.auth a,fun edge mem => h.bucket (edges edge mem)⟩

theorem cat_preserved {f g v w id path bytes}
    (read : Probe.inspect f (View.cat v id path) = .ok bytes)
    (keep : Extends f g) (pub : seen (View.log w) id = true) :
    Probe.inspect g (w.cat id path) = .ok bytes := by
  obtain ⟨old,s,b,items,key,root,edge,childRead,hit,blob⟩ := cat_path read
  simp [View.root,old] at root
  have root' : Probe.inspect g (w.root id) = .ok s := by
    simpa [View.root,pub] using readable_root (keep.auth (snapshot_auth root))
  obtain ⟨raw,obj,check⟩ := Probe.sequence childRead
  have child' : Probe.inspect g (child [] (slot path) b) = .ok items := by
    apply Probe.chain (readable_object (keep.backed (load_backed obj)))
    rw [Probe.inspect_lift] at check ⊢
    exact check
  unfold View.cat
  apply Probe.chain root'
  simp only [edge]
  apply Probe.chain child'
  simp only [hit]
  exact readable_blob (keep.backed blob)

def catPlan (id path : String) : Probe Plan := do
  return .answer (← (← openView).cat id path)

theorem dispatch_cat (dir id path) : dispatch dir ["cat",id,path] =
    repository dir false (fun _ => catPlan id path) := rfl

-- Projection onto object files alongside the two journals in Image.
-- Until the first directory sync, bound the visible renames by the
-- entire proposed batch. This permits even more cuts than the program.
def crossed (pre : List Step) : Bool :=
  pre.any fun s => match s with | .barrier _ => true | _ => false

inductive FileSessions (admit : Probe.Files → Proposal → Prop) : Image → Probe.Files → Image → Probe.Files → Probe.Files → Prop where
  | start (i f) : FileSessions admit i f i f f
  | cut {base f i durable live} {p : Proposal} {pre : List Step} {kept : Batch} :
      FileSessions admit base f i durable live → i.live = p.prior.log → Fresh live p.batch → admit live p →
      pre <+: Step.program p.batch p.bytes → kept ⊆ p.batch →
      (crossed pre = true → kept = p.batch) →
      FileSessions admit base f (pre.foldl (effect p) i)
        (if crossed pre then overlay live kept else durable) (overlay live kept)
  | crash {base f i durable live disk} (survives : Bool) :
      FileSessions admit base f i durable live → Extends durable disk → Extends disk live →
      FileSessions admit base f ⟨i.crash survives,i.crash survives⟩ disk disk

theorem FileSessions.projects {admit base f i d l} (run : FileSessions admit base f i d l) :
    Sessions base i ∧ Extends f d ∧ Extends f l := by
  induction run with
  | start => exact ⟨.stop _,.refl _,.refl _⟩
  | cut _ log fresh _ pre sub _ ih =>
    have keep := ih.2.2.trans (fresh.preserves sub)
    refine ⟨.cut ih.1 log fresh.separate pre,?_,keep⟩
    split
    · exact keep
    · exact ih.2.1
  | crash survives _ saved _ ih =>
    have keep := ih.2.1.trans saved
    exact ⟨.crash survives ih.1,keep,keep⟩

-- Start with a readable payload at the acknowledged ID. Later cuts may
-- drop unflushed orphans. The host supplies the chosen journal on reopen.
theorem read_after_restart {admit} {p : Proposal} {dir t reply start f v path bytes i d l g w}
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply))
    (sep : Separate p.batch)
    (first : Probe.inspect f (View.cat v p.row.next path) = .ok bytes)
    (later : FileSessions admit ((Step.program p.batch p.bytes).foldl (effect p) start) f i d l)
    (survives : Bool) (chosen : View.log w = i.crash survives)
    (disk : OnDisk g w) (saved : Extends d g)
    {fd trace result} (names : Probe.Names g)
    (run : Script.Runs (Probe.run fd (catPlan p.row.next path)) trace result)
    (io : Probe.Reads fd g trace) :
    reply = idLine p.row.next ∧ result = .ok (.answer bytes) := by
  obtain ⟨sessions,keep,_⟩ := later.projects
  obtain ⟨out,mem,_⟩ := no_lost_receipt ack sep sessions survives
  have pub : seen w.log p.row.next = true := by
    rw [chosen]
    exact List.any_eq_true.mpr ⟨p.event,mem,by simp [Proposal.event,Row.attach]⟩
  rw [← Probe.reads_refine _ names run io]
  exact ⟨out,Probe.chain (open_iff.mpr disk)
    (Probe.chain (cat_preserved first (keep.trans saved) pub) rfl)⟩

end Tig
