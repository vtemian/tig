import Available
import CheckPrefixes

namespace Tig.Scan
open Probe

-- A complete prefix of the executable fold. The state includes the
-- exact slot/digest pairs and the set of checked blob IDs.
inductive Across {α : Type} (dir : UInt32) (op : Visited → α → Probe Visited)
    (start : Visited) : List α → Trace → Visited → Prop where
  | start : Across dir op start [] [] start
  | add {xs t u mid last x} : Across dir op start xs t mid →
      Script.Runs ((op mid x).run dir) u (.ok last) →
      Across dir op start (xs ++ [x]) (t ++ u) last

variable {α : Type} {dir : UInt32} {op : Visited → α → Probe Visited}
  {a b : Visited} {xs ys : List α} {t u : Trace} {e : String}

def Stopped (dir : UInt32) (op : Visited → α → Probe Visited) (a : Visited)
    (xs : List α) (t : Trace) (e : String) :=
  ∃ before x rest prior last b, xs = before ++ x::rest ∧ t = prior ++ last ∧
    Across dir op a before prior b ∧ Script.Runs ((op b x).run dir) last (.error e)

theorem Across.walk (h : Across dir op a xs t b) : Walk dir t := by
  induction h with
  | start => exact .still
  | add _ run ih => exact ih.join (Probe.walk run)

theorem Across.done {c} (h : Across dir op a xs t b)
    (run : Script.Runs ((ys.foldlM op b).run dir) u (.ok c)) :
    Across dir op a (xs ++ ys) (t ++ u) c := by
  induction ys generalizing b t u xs with
  | nil => cases run; simpa using h
  | cons x ys ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨mid,left,right,rfl,step,tail⟩ := split_run run
    simpa [List.append_assoc] using ih (h.add step) tail

theorem Across.failed (h : Across dir op a xs t b)
    (run : Script.Runs ((ys.foldlM op b).run dir) u (.error e)) :
    Stopped dir op a (xs ++ ys) (t ++ u) e := by
  induction ys generalizing b t u xs with
  | nil => cases run
  | cons x ys ih =>
    rw [List.foldlM_cons] at run
    rcases split_any run with ⟨_,eq,fail⟩ | ⟨mid,left,right,rfl,step,tail⟩
    · cases eq; exact ⟨xs,x,ys,t,u,b,rfl,rfl,h,fail⟩
    · simpa [List.append_assoc] using ih (h.add step) tail

theorem Stopped.walk (h : Stopped dir op a xs t e) : Walk dir t := by
  obtain ⟨_,_,_,_,_,_,_,rfl,prior,bad⟩ := h
  exact prior.walk.join (Probe.walk bad)

variable {item : String × String} {items : Entries}

def BlobVisit (dir : UInt32) (a : Visited) (item : String × String)
    (t : Trace) (out : Result Visited) :=
  if a.blobs.contains item.2 then t = [] ∧ out = .ok a
  else (∃ e, out = .error e ∧ Decoded dir [] item.2 (strip "blob") t (.error e)) ∨
    ∃ bytes, Decoded dir [] item.2 (strip "blob") t (.ok bytes) ∧
      out = .ok { a with blobs := a.blobs.insert item.2 }

theorem blob_visit {out} (run : Script.Runs ((visitBlob a item).run dir) t out) :
    BlobVisit dir a item t out := by
  unfold visitBlob at run
  unfold BlobVisit
  split
  · next hit => rw [if_pos hit] at run; cases run; exact ⟨rfl,rfl⟩
  · next miss =>
    rw [if_neg miss] at run
    rcases split_any run with ⟨_,_,bad⟩ | ⟨_,_,_,rfl,skip,more⟩
    · cases bad
    cases skip
    rcases split_any more with ⟨msg,rfl,bad⟩ | ⟨value,_,_,rfl,got,done⟩
    · exact .inl ⟨_,rfl,Probe.decoded bad⟩
    · cases done
      rw [List.nil_append,List.append_nil]
      exact .inr ⟨_,Probe.decoded got,rfl⟩

theorem blob_miss (run : Script.Runs ((visitBlob a item).run dir) t (.error e)) :
    a.blobs.contains item.2 = false ∧ Decoded dir [] item.2 (strip "blob") t (.error e) := by
  have h := blob_visit run
  unfold BlobVisit at h
  split at h
  · cases h.2
  · next no =>
    rcases h with ⟨_,eq,bad⟩ | ⟨_,_,eq⟩
    · cases eq; exact ⟨Bool.eq_false_iff.mpr no,bad⟩
    · contradiction

def entered (a : Visited) (item : String × String) :=
  { a with buckets := item :: a.buckets }

def BucketVisit (dir : UInt32) (a : Visited) (item : String × String)
    (t : Trace) (out : Result Visited) :=
  if a.buckets.contains item then t = [] ∧ out = .ok a
  else (∃ e, out = .error e ∧ Decoded dir [] item.2 (Probe.buckets item.1) t (.error e)) ∨
    ∃ items x y, t = x ++ y ∧ Decoded dir [] item.2 (Probe.buckets item.1) x (.ok items) ∧
      match out with
      | .error e => Stopped dir visitBlob (entered a item) items y e
      | .ok b => Across dir visitBlob (entered a item) items y b

theorem bucket_visit {out} (run : Script.Runs ((visitBucket a item).run dir) t out) :
    BucketVisit dir a item t out := by
  unfold visitBucket at run
  unfold BucketVisit
  split
  · next hit => rw [if_pos hit] at run; cases run; exact ⟨rfl,rfl⟩
  · next miss =>
    rw [if_neg miss] at run
    rcases split_any run with ⟨_,_,bad⟩ | ⟨_,_,_,rfl,skip,more⟩
    · cases bad
    cases skip
    rcases split_any more with ⟨msg,rfl,bad⟩ | ⟨value,x,y,rfl,got,tail⟩
    · exact .inl ⟨_,rfl,Probe.decoded bad⟩
    · refine .inr ⟨value,x,y,rfl,Probe.decoded got,?_⟩
      cases out with
      | error => exact Across.failed .start tail
      | ok => exact Across.done .start tail

theorem bucket_miss (run : Script.Runs ((visitBucket a item).run dir) t (.error e)) :
    a.buckets.contains item = false ∧
    (Decoded dir [] item.2 (Probe.buckets item.1) t (.error e) ∨
      ∃ group x y, t = x ++ y ∧ Decoded dir [] item.2 (Probe.buckets item.1) x (.ok group) ∧
        Stopped dir visitBlob (entered a item) group y e) := by
  have h := bucket_visit run
  unfold BucketVisit at h
  split at h
  · cases h.2
  · next no =>
    refine ⟨Bool.eq_false_iff.mpr no,?_⟩
    rcases h with ⟨_,eq,bad⟩ | rest
    · cases eq; exact .inl bad
    · exact .inr rest

-- Even if the prefix runs against an arbitrary cache, every error
-- needs an actual failed decoder on a miss in the remaining input.
theorem failed_blobs (h : Stopped dir visitBlob a items t e) :
    Walk dir t ∧ ∀ f, Available dir f t → (∀ p ∈ items, BlobBacked f p.2) → False := by
  refine ⟨h.walk,?_⟩
  intro f reads backed
  obtain ⟨_,x,_,_,_,_,rfl,rfl,prior,run⟩ := h
  have bad := (blob_miss run).2
  obtain ⟨data,file⟩ := backed x (List.mem_append_right _ (.head _))
  cases bad.available (reads.split prior.walk bad.walk).2 file (tag_exact "blob" data)

theorem failed_slots (h : Stopped dir visitBucket a items t e) :
    Walk dir t ∧ ∀ f, Available dir f t → (∀ p ∈ items, BucketBacked f p) → False := by
  refine ⟨h.walk,?_⟩
  intro f reads backed
  obtain ⟨_,x,_,_,_,_,rfl,rfl,prior,run⟩ := h
  have here := (reads.split prior.walk (Probe.walk run)).2
  obtain ⟨group,file,parse,_,linked⟩ := backed x (List.mem_append_right _ (.head _))
  rcases (bucket_miss run).2 with bad | ⟨_,_,_,rfl,good,fail⟩
  · cases bad.available here file parse
  · obtain ⟨left,right⟩ := here.split good.walk fail.walk
    cases good.available left file parse
    exact (failed_blobs fail).2 _ right (fun p mem => (linked p mem).2)

end Tig.Scan
