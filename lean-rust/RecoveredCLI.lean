import BranchReplay
import WireSeals
import CacheProjection

namespace Tig.Existing
open Numbered WireFrame WireCache WireMaps WireIndex

def reply (v : View) := object (refs (journal v)).toList

-- Keep replay, cache, scan and the successful stdout write in the
-- same trace. Stability is only used for interpreting the object reads.
def Verified (dir : UInt32) (v : View) (load audit : Trace) :=
  let rows := v.rows.map Prod.fst
  let stamp := utf8 (lastSeal "" rows)
  ∃ (a : Dictionary) (seed : a.Seeded), ∃ table ids,
    let rs := entries (a.index seed) v.rows.reverse
    a.Covers v.rows.reverse ∧ Cached a dir [] rs table ids load ∧
    Replayed a a (journal v) stamp rs stamp ids ∧ ids.Nodup ∧ Disk.Digests a.sealOf rs ∧
    (∀ f, Probe.Stable dir f load →
      Log.Bound (Disk.target (a.codec f) (Grant.listed rs)) rs ∧
        Disk.Exact (a.codec f) (Grant.listed rs) ids) ∧
    (∀ q, a.lookup ((refs (journal v))[q]?.getD []) = numeric rs (a.lookup q)) ∧
    (∃ final, Scan.Across dir (Scan.visit v) {} (Scan.ids v) audit final ∧
      Scan.Valid dir audit final ∧ ∀ id ∈ Scan.ids v, Scan.Root dir audit id) ∧
    (∀ q, Listed q (journal v) → ∃ id, utf8 id = q ∧ Scan.Root dir audit id) ∧
    (∀ f, Probe.Stable dir f audit → ClosedLog f v.log) ∧
    (∀ f, Probe.Stable dir f (load ++ audit) →
      ClosedLog f v.log ∧
      (∀ q, Listed q (journal v) → ∃ id, utf8 id = q ∧ Continuity.Family f v.log id) ∧
      ∃ b, a.Respects b ∧ b.CoversGraph f v.log ∧
        ∀ g, Extends f g → Recovered b f g rs ids a.sealOf) ∧
    Probe.Walk dir load ∧ Probe.Walk dir audit

theorem verify {dir v load audit data}
    (read : readLog data = .ok (v.rows.map Prod.fst))
    (attached : Script.Runs ((attachRows [] (v.rows.map Prod.fst)).run dir) load (.ok v.rows))
    (scan : Script.Runs (v.audit.run dir) audit (.ok v.refs))
    {a : Dictionary} (seed : a.Seeded) (all : a.Covers v.rows.reverse) :
    Verified dir v load audit := by
  obtain ⟨tab,ids,cache,loaded,distinct,answers⟩ :=
    reconstructed (v := v) seed all read attached
  have hashes := WireSeals.digests read loaded
  have walks := Probe.walk attached
  have scanned := Probe.walk scan
  have closed (f) (ok : Probe.Stable dir f audit) : ClosedLog f v.log :=
    (Continuity.closed_iff v f).mp ((Scan.audit scan).2.2 f ok)
  refine ⟨a,seed,tab,ids,all,cache,loaded,distinct,hashes,?_,answers,
    (Scan.scanned scan).2,fun _ h => WireCache.published scan h,closed,?_,walks,scanned⟩
  · intro f stable
    exact projected_roots seed cache stable (Extends.refl f)
      (Dictionary.respects (b := a) (fun _ _ h => h)) (Grant.restricted _ _)
  · intro f stable
    obtain ⟨left,right⟩ := stable.split walks scanned
    have old := closed f right
    obtain ⟨b,keep,usable⟩ := Dictionary.complete old a seed
    have graph := usable b (fun _ _ h => h)
    refine ⟨old,fun _ h => stored_parents seed all read attached left h,
      b,Dictionary.respects keep,graph,fun g grow =>
        reconstructed_index seed loaded cache left grow (Dictionary.respects keep) ?_ hashes⟩
    intro id live
    apply graph.seen
    apply BranchDecision.seen_live
    simpa [BranchDecision.live,events,journal,written] using live

theorem cli_recover {args path t} (which : route args = some (path,Command.words .recover))
    (ok : Script.Runs (choose args) t 0) :
    ∃ dir v opening lock first data load audit closed out,
      directoryPath path ∧ OpenedDir path false dir opening ∧ Reply.errno lock = 0 ∧
      Script.Runs ((Probe.get "journal").run dir) first (.ok (some data)) ∧
      readLog data = .ok (v.rows.map Prod.fst) ∧
      Verified dir v load audit ∧
      t = opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ (first ++ load) ++ audit ++
        [(⟨.close,dir,[]⟩,closed),(⟨.write,1,reply v⟩,out)] ∧
      Reply.errno out = 0 ∧ Writing.Sent 1 (reply v) out := by
  obtain ⟨dir,v,bytes,work,action,body,ok⟩ := success rfl which ok
  obtain ⟨input,opening,lock,replay,rest,closed,out,pathOK,stdin,opened,held,_,loaded,
    plan,finish,eq,good,sent⟩ := ok
  obtain ⟨first,load,data,rfl,get,read,_,attached,a,seed,all,_⟩ := loaded
  have emp : input = [] := stdin.2
  subst input
  simp only [after] at plan
  obtain ⟨_,_,_,rfl,inner,last⟩ := Probe.split_run plan
  cases last
  obtain ⟨_,_,_,rfl,scan,body⟩ := Probe.split_run inner
  cases body
  cases finish
  obtain ⟨rfl,_⟩ := Scan.scanned scan
  have json : jsonObject v.refs = reply v := exact_bytes read
  rw [json] at eq sent
  exact ⟨dir,v,opening,lock,first,data,load,_,closed,out,pathOK,opened,held,get,read,
    verify read attached scan seed all,by simpa using eq,good,sent⟩

end Tig.Existing
