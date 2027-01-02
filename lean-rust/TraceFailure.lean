import WireAnswer
import Ordinary

namespace Tig.TraceFailure
open Probe

-- Record both the diagnostic request and the status for any reply,
-- including a failed write to stderr.
def Normal (e : String) := report (.error e) = emit 2 (line (utf8 e)) 1 ∧ status e = 1

theorem normal {e} (ok : status e = 1) : Normal e :=
  ⟨by rw [report,ok],ok⟩

theorem delivered {e t code} (ok : Normal e) (sent : Delivered (.error e) t code) :
    code = 1 ∧ ∃ reply, t = [(⟨.write,2,line (utf8 e)⟩,reply)] :=
  ⟨sent.error.1.trans ok.2,sent.error.2⟩

variable {dir : UInt32} {batch : Batch} {id q e : String} {t : Trace}

theorem probed (h : Probed dir batch id t (.error e)) : Normal e := by
  generalize eq : Except.error e = result at h
  cases h with
  | opened =>
    split at eq
    · cases eq; exact normal rfl
    · contradiction
  | _ => cases eq <;> exact normal rfl

theorem fetched (h : Fetched dir batch id t (.error e)) : Normal e := by
  rcases h with bad | ⟨_,rfl⟩
  · exact probed bad
  · exact normal rfl

theorem decoded {α} {parse : Bytes → Result α} (ordinary : ∀ raw, Ordinary (parse raw))
    (h : Decoded dir batch id parse t (.error e)) : Normal e := by
  rcases h.failure with bad | ⟨_,rfl⟩ | ⟨raw,_,⟨_,rfl⟩ | ⟨_,bad⟩⟩
  · exact probed bad
  · exact normal rfl
  · exact normal rfl
  · exact normal (ordinary raw e bad)

theorem target (h : Decoded dir batch id readSnapshot t (.error e)) : Normal e :=
  decoded Ordinary.snapshot h

theorem bucket {key}
    (h : Decoded dir batch id (Probe.buckets key) t (.error e)) : Normal e :=
  decoded (fun raw => Ordinary.bucket raw key) h

theorem blob (h : Decoded dir batch id (strip "blob") t (.error e)) : Normal e :=
  decoded (fun _ => Ordinary.tag rfl) h

theorem root {j} (h : Lookup.Root dir batch j id t (.error e)) : Normal e := by
  cases h with
  | absent => exact normal rfl
  | read _ failure => exact target failure

theorem search {tree} (h : Lookup.Searched dir batch tree q t (.error e)) : Normal e := by
  cases h with
  | absent => exact normal rfl
  | failed _ bad => exact bucket bad
  | read _ _ child =>
    cases child with
    | absent => exact normal rfl
    | read _ bad => exact blob bad

theorem lookup {j} (h : Lookup.Looked dir batch j id q t (.error e)) : Normal e := by
  cases h with
  | failed bad => exact root bad
  | read _ rest => exact search rest

theorem slots {a tree} (bad : Scan.Stopped dir visitBucket a tree t e) : Normal e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,fail⟩ := bad
  rcases (Scan.bucket_miss fail).2 with err | ⟨_,_,_,_,_,nested⟩
  · exact bucket err
  · obtain ⟨_,_,_,_,_,_,_,_,_,lost⟩ := nested
    exact blob (Scan.blob_miss lost).2

theorem damaged {v} (h : Scan.Damaged dir v t e) : Normal e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,bad⟩ := h
  rcases bad with fault | ⟨_,_,_,_,_,nested⟩
  · exact target fault
  · exact slots nested

theorem journal {data} (bad : readLog data = .error e) : Normal e :=
  normal (Ordinary.journal data e bad)

theorem opening (failed : Numbered.WireCache.Problem dir t e) : Normal e := by
  cases failed with
  | io | missing => exact normal rfl
  | malformed _ bad => exact journal bad
  | decoded _ _ _ reason =>
    rcases reason with miss | ⟨rfl,_⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,bad⟩,_⟩ := miss
      generalize eq : Except.error e = result at bad
      cases bad with
      | read => contradiction
      | failed err => cases eq; exact target err
    · exact normal rfl

theorem recover (failed : Script.Runs (recoverPlan.run dir) t (.error e)) : Normal e := by
  rcases Scan.recovery failed with ⟨_,eq,unloaded⟩ | ⟨_,_,_,_,_,⟨_,eq,bad⟩ | ⟨eq,_⟩⟩
  · cases eq; exact opening unloaded.problem
  · cases eq; exact damaged bad
  · contradiction

theorem attached {path create} (h : Denied path create t e) : Normal e :=
  normal (access_exit h.reason)

theorem attach_failure {path create out code} (h : Denied path create t e)
    (sent : Delivered (.error e) out code) :
    NoInstall t ∧ code = 1 ∧ ∃ reply, out = [(⟨.write,2,line (utf8 e)⟩,reply)] :=
  ⟨h.safe,delivered (attached h) sent⟩

-- Use the very lookup and dictionary extension from the cat planner.
theorem unpublished_cat {v : View} {earlier result out code}
    (opened : Numbered.WireCache.Loaded dir earlier v)
    (run : Script.Runs ((v.cat id q).run dir) t result)
    (sent : Delivered result out code)
    (missing : ¬ Numbered.WireIndex.Listed (utf8 id) (Numbered.WireMaps.journal v)) :
    t = [] ∧ result = .error "unpublished snapshot" ∧ code = 1 ∧
      ∃ reply, out = [(⟨.write,2,line (utf8 "unpublished snapshot")⟩,reply)] := by
  obtain ⟨_,_,_,_,_,_,_,_,a,seed,all,prefixOK,_⟩ := opened
  obtain ⟨i,⟨_,keep,key⟩,got⟩ := Numbered.Access.cat seed all run
  have absent : Numbered.published i (Numbered.entries (a.index seed) v.rows.reverse) = 0 :=
    Classical.byContradiction fun present =>
      missing (Numbered.WireIndex.recorded_in prefixOK.aligned keep key present)
  rcases got with ⟨_,r,eq⟩ | ⟨_,_,_,_,r,_⟩
  · rcases r with ⟨_,stop,why⟩ | ⟨known,_⟩
    · cases why
      subst result
      exact ⟨stop,rfl,delivered (normal rfl) sent⟩
    · contradiction
  · rcases r with ⟨_,_,why⟩ | ⟨known,_⟩ <;> contradiction

end Tig.TraceFailure
