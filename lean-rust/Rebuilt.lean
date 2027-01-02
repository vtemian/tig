import Reconstructed
import Seals

namespace Tig.Numbered.Dictionary

theorem observations {a : Dictionary} (seed : a.Seeded) {f g bs db}
    (all : a.Covers bs) (read : Grounded f bs) (grow : Extends f g)
    (bound : ∀ e ∈ entries (a.index seed) bs, db e.next = e.next) :
    Log.Bound (Disk.target (a.codec g) db) (entries (a.index seed) bs) := by
  induction bs with
  | nil => simp [entries,Log.Bound]
  | cons b bs ih =>
    rw [entries] at bound ⊢
    have tail : a.Covers bs := fun t h => all t (by simp [symbols,h])
    unfold Log.Bound
    rw [List.forall_mem_cons]
    refine ⟨?_,ih tail (fun p h => read p (.tail _ h)) (fun e h => bound e (.tail _ h))⟩
    have auth := read b (.head _)
    have src : a.Source f b.1.next (snapshot b.2) :=
      ⟨all b.1.next (by simp [symbols,bindEvent,Row.attach]),auth.2.1,auth.1⟩
    have decoded : a.info g (a.code b.1.next) = a.snapshotInfo b.2 := by
      rw [src.info grow,decode,auth.2.2]
    have present : db (a.code b.1.next) = a.code b.1.next := bound _ (.head _)
    have nz : a.code b.1.next ≠ 0 := (src.realize grow).1
    have opt (s : String) : a.parentID s =
        token (a.index seed) (if s.isEmpty then none else some s) := by
      unfold parentID
      split <;> rfl
    simp only [Disk.target,Log.target,number,bindEvent,Row.attach,Graph.kind,codec,
      show (a.index seed).id = a.code from rfl,present,if_neg nz,decoded,
      snapshotInfo,children,List.length_map,opt]

def roots (a : Dictionary) (v : View) := (unique (v.log.map Event.next)).map a.code

theorem roots_exact {a : Dictionary} (seed : a.Seeded) (v : View) :
    (a.roots v).Nodup ∧ ∀ i, i ∈ a.roots v ↔ ∃ e ∈ v.log, a.code e.next = i := by
  obtain ⟨sorted,keys⟩ := unique_exact (v.log.map Event.next)
  refine ⟨List.pairwise_map.mpr (sorted.imp fun h eq =>
    String.ne_of_lt h ((a.index seed).unique eq)),?_⟩
  intro i
  simp only [roots,List.mem_map,keys]
  constructor
  · rintro ⟨_,⟨e,mem,rfl⟩,hit⟩
    exact ⟨e,mem,hit⟩
  · rintro ⟨e,mem,hit⟩
    exact ⟨_,⟨e,mem,rfl⟩,hit⟩

-- Use the decoded row count and the actual stamp from the packed
-- journal. Do not copy the cursor from the numeric replay.
def marker (a : Dictionary) (v : View) : Log.Cursor :=
  (v.rows.length,(a.lookup (utf8 v.image.stamp)).getD 0)

theorem anchored {a : Dictionary} (seed : a.Seeded) {v : View}
    (all : a.Covers v.rows.reverse) :
    cursor (entries (a.index seed) v.rows.reverse) = a.marker v := by
  obtain ⟨count,stamp⟩ := Permit.frame seed all
  have size (bs) : (entries (a.index seed) bs).length = bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => exact congrArg Nat.succ ih
  rw [List.reverse_reverse] at stamp
  exact Prod.ext (count.trans ((size _).trans List.length_reverse))
    (by simp [marker,v.image.last,stamp])

def disk (a : Dictionary) (seed : a.Seeded) (f g : Probe.Files) (v : View) : Disk.Image :=
  let rs := entries (a.index seed) v.rows.reverse
  ⟨Layers.index (a.available f) (a.codec g) rs,rs,a.marker v⟩

def Rebuilt (a : Dictionary) (seed : a.Seeded) (f : Probe.Files) (v : View) :=
  (a.roots v).Nodup ∧ ∀ g, Extends f g →
    let d := a.disk seed f g v
    let c := a.codec g
    Layers.Backed (a.available f) d.db ∧ Disk.Exact c d.db (a.roots v) ∧
    Disk.Passes c d (a.roots v) ∧ Disk.Ready c a.sealOf d

theorem rebuilt {f bytes} (ok : Probe.inspect f recoverPlan = .ok (.answer bytes))
    (a : Dictionary) (seed : a.Seeded) :
    ∃ (v : View) (d : Dictionary) (good : d.Seeded),
      OnDisk f v ∧ bytes = jsonObject v.refs ∧ a.Keeps d ∧ d.Covers v.rows.reverse ∧
      d.Rebuilt good f v := by
  obtain ⟨v,d,good,diskOK,rfl,keep,all,auditOK,graph⟩ := reconstructed ok a seed
  obtain ⟨distinct,listed⟩ := roots_exact good v
  refine ⟨v,d,good,diskOK,rfl,keep,all,distinct,fun g grow => ?_⟩
  obtain ⟨valid,scan,rootsOK⟩ := graph g grow
  let image := d.disk good f g v
  have exactIDs : Disk.Exact (d.codec g) image.db (d.roots v) :=
    fun i => (rootsOK i).trans (listed i).symm
  obtain ⟨data,_,decoded,auth⟩ := diskOK
  have targets : Log.Bound (Disk.target (d.codec g) image.db) image.rows := by
    apply observations good all (fun p h => auth p (List.mem_reverse.mp h)) grow
    intro e mem
    apply (Layers.membership _ _ _ _).1
    exact List.any_eq_true.mpr ⟨e,mem,beq_self_eq_true _⟩
  have passes : Disk.Passes (d.codec g) image (d.roots v) := by
    refine ⟨scan,Log.checked.mpr ⟨auditOK,?_,anchored good all,?_⟩⟩
    · apply List.all_eq_true.mpr
      intro i hit
      obtain ⟨e,mem,rfl⟩ := (listed i).mp hit
      have seen : Tig.seen v.log e.next = true := List.any_eq_true.mpr ⟨e,mem,beq_self_eq_true _⟩
      apply bne_iff_ne.mpr
      change published _ (entries (d.index good) v.rows.reverse) ≠ 0
      rw [(published_iff d good v _).mpr seen]
      exact (d.index good).positive _
    · change v.rows.length ≠ 0
      exact fun nil => (log_canonical decoded).2 (by simp [List.length_eq_zero_iff.mp nil])
  exact ⟨valid.1,exactIDs,passes,Disk.sound targets (rows_sealed good all) exactIDs passes⟩

theorem recovered_disk {dir t f bytes} (names : Probe.Names f)
    (run : Script.Runs (recoverPlan.run dir) t (.ok (.answer bytes)))
    (reads : Probe.Reads dir f t) :
    ∃ (v : View) (d : Dictionary) (good : d.Seeded), OnDisk f v ∧ bytes = jsonObject v.refs ∧
      initial.Keeps d ∧ d.Covers v.rows.reverse ∧ d.Rebuilt good f v :=
  rebuilt (Probe.reads_refine _ names run reads) initial initial_seeded

-- Start at the CLI trace. Identify the exact lock, read-only segment,
-- close and successful stdout request before interpreting the reads.
theorem cli_recover {args path t} (routeOK : route args = some (path,["recover"]))
    (run : Script.Runs (choose args) t 0) :
    ∃ bytes dir opening lock before closed reply,
      OpenedDir path false dir opening ∧ Reply.errno lock = 0 ∧
      t = (opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ before ++ [(⟨.close,dir,[]⟩,closed)]) ++
        [(⟨.write,1,bytes⟩,reply)] ∧ Reply.errno reply = 0 ∧
      Probe.ReadOnly before ∧ Script.Runs (recoverPlan.run dir) before (.ok (.answer bytes)) ∧
      ∀ f, Probe.Names f → Probe.Reads dir f before →
        ∃ (v : View) (d : Dictionary) (good : d.Seeded), OnDisk f v ∧ bytes = jsonObject v.refs ∧
          initial.Keeps d ∧ d.Covers v.rows.reverse ∧ d.Rebuilt good f v := by
  obtain ⟨bytes,ops,reply,action,success,rfl⟩ := routed_zero routeOK run
  rw [dispatch_recover] at action
  obtain ⟨_,dir,opening,lock,parent,before,rest,closed,plan,opened,held,sync,rfl,probe,finish⟩ :=
    repository_success action
  have query : ∃ bs, plan = Plan.answer bs := by
    change Script.Runs (recoverPlan.run dir) before (.ok plan) at probe
    unfold recoverPlan at probe
    obtain ⟨_,_,_,_,_,audit⟩ := Probe.split_run probe
    obtain ⟨_,_,_,_,_,last⟩ := Probe.split_run audit
    cases last
    exact ⟨_,rfl⟩
  obtain ⟨bs,rfl⟩ := query
  cases finish
  change parent = [] at sync
  subst parent
  exact ⟨_,dir,opening,lock,before,closed,reply,opened,held,by simp,success,
    Probe.readonly _ _ probe,probe,fun _ names reads => recovered_disk names probe reads⟩

end Tig.Numbered.Dictionary
