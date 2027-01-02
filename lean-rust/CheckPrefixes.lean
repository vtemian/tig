import Production
import Slots

namespace Tig.Probe
open Numbered Numbered.Dictionary

variable {dir : UInt32} {batch cache start stop : Batch} {tree xs ys : Entries}
  {t u : Trace} {e : String}

theorem check_start (dir : UInt32) (batch : Batch) (tree : Entries) :
    Walk dir [] ∧ Children dir batch blobs [] [] none ∧ Children dir batch buckets [] [] none ∧
      Prefetched dir batch tree [] [] [] [] :=
  ⟨.still,.nil,.nil,.nil _⟩

-- The reference loops advance from the left. Append one or several
-- successful iterations to the exact prefix already consumed.
theorem Children.append {α} {parse : String → Bytes → Result α} {out}
    (prior : Children dir batch parse xs t none) (more : Children dir batch parse ys u out) :
    Children dir batch parse (xs ++ ys) (t ++ u) out := by
  generalize eq : (none : Option String) = status at prior
  induction prior with
  | nil => exact more
  | failed => contradiction
  | step got _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .step got (ih eq)

theorem Children.advance {α} {parse : String → Bytes → Result α} {key id body}
    (prior : Children dir batch parse xs t none)
    (got : Decoded dir batch id (parse key) u (.ok body)) :
    Walk dir (t ++ u) ∧ Children dir batch parse (xs ++ [(key,id)]) (t ++ u) none := by
  have one : Children dir batch parse [(key,id)] u none := by
    simpa using Children.step got (Children.nil (parse := parse))
  exact ⟨prior.walk.join got.walk,prior.append one⟩

def edgeFor (pair : String × String) : Edge :=
  let tag := slotNumber pair.1
  (tag,2,tag)

def parseEdge (pair : String × String) : Option Edge :=
  (Slots.parse (utf8 pair.1)).map fun tag => (tag,2,tag)

theorem checked_tag {key id body}
    (got : Decoded dir batch id (buckets key) u (.ok body)) :
    Slots.parse (utf8 key) = some (slotNumber key) ∧
      parseEdge (key,id) = some (edgeFor (key,id)) := by
  obtain ⟨_,_,_,read⟩ := got.success
  have tag := (Slots.validated read).1
  exact ⟨tag,by simp [parseEdge,edgeFor,tag]⟩

theorem Children.edges (h : Children dir batch buckets xs t none) :
    xs.mapM parseEdge = some (xs.map edgeFor) := by
  generalize eq : (none : Option String) = status at h
  induction h with
  | nil => rfl
  | failed => contradiction
  | step got _ ih => simp [List.mapM_cons,(checked_tag got).2,ih eq]

theorem bucket_step {key id body} (prior : Children dir batch buckets xs t none)
    (got : Decoded dir batch id (buckets key) u (.ok body)) :
    (xs ++ [(key,id)]).mapM parseEdge = some (xs.map edgeFor ++ [(slotNumber key,2,slotNumber key)]) ∧
      Walk dir (t ++ u) ∧ Children dir batch buckets (xs ++ [(key,id)]) (t ++ u) none := by
  have next := prior.advance got
  exact ⟨by rw [next.2.edges,List.map_append]; rfl,next⟩

theorem bucket_failed (run : Script.Runs ((scanChildren xs batch).run dir) t (.error e)) :
    Walk dir t ∧ ∃ before key id rest earlier last,
      xs = before ++ (key,id)::rest ∧ t = earlier ++ last ∧
      Children dir batch buckets before earlier none ∧
      before.mapM parseEdge = some (before.map edgeFor) ∧
      Decoded dir batch id (buckets key) last (.error e) := by
  have h := check_buckets run
  obtain ⟨before,key,id,rest,earlier,last,eq,tr,ok,bad⟩ := Children.first_failure h
  exact ⟨h.walk,before,key,id,rest,earlier,last,eq,tr,ok,ok.edges,bad⟩

theorem blob_failed (run : Script.Runs ((checkBlobs batch xs).run dir) t (.error e)) :
    Walk dir t ∧ ∃ before path id rest earlier last,
      xs = before ++ (path,id)::rest ∧ t = earlier ++ last ∧
      Children dir batch blobs before earlier none ∧ Decoded dir batch id (blobs path) last (.error e) :=
  ⟨walk run,Children.first_failure (check_blobs run)⟩

variable {prior more : Changes}

theorem Prefetched.append (h : Prefetched dir batch tree start prior t cache)
    (next : Prefetched dir batch tree cache more u stop) :
    Prefetched dir batch tree start (prior ++ more) (t ++ u) stop := by
  induction h with
  | nil => exact next
  | absent gone _ ih => exact .absent gone (ih next)
  | hit key found _ ih => exact .hit key found (ih next)
  | read key miss got _ ih =>
    rw [List.append_assoc]
    exact .read key miss got (ih next)

theorem prefetch_step {path value}
    (h : Prefetched dir batch tree start prior t cache)
    (run : Script.Runs ((prefetch tree batch cache (path,value)).run dir) u (.ok stop)) :
    Walk dir (t ++ u) ∧ Prefetched dir batch tree start (prior ++ [(path,value)]) (t ++ u) stop := by
  have one := Prefetched.cons run (.nil stop)
  rw [List.append_nil] at one
  exact ⟨h.walk.join (walk run),h.append one⟩

theorem prefetch_failed
    (run : Script.Runs ((prior.foldlM (prefetch tree batch) start).run dir) t (.error e)) :
    Walk dir t ∧ FailedInput dir batch tree start prior t e :=
  ⟨walk run,failed_input run⟩

end Tig.Probe
