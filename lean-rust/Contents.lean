import CatTrace
import Payload
import Query

namespace Tig.Contents

-- The outer option reports a verification failure. The inner option
-- distinguishes an absent path from a payload of length zero.
def fetch (f : Probe.Files) : Option String → Option (Option Bytes)
  | none => some none
  | some id => (f id).bind fun raw =>
    if address raw = id then (strip "blob" raw).toOption.map some else none

def readFile (f : Probe.Files) (id q : String) := (Query.lookupID f id q).bind (fetch f)

theorem body {f id raw data} (file : Backed f [] id raw)
    (ok : strip "blob" raw = .ok data) : fetch f (some id) = some (some data) := by
  simp [fetch,disk_only file,file.2.1,ok,Except.toOption]

theorem identified {f key value} (found : fetch f key = some value) :
    key = value.map blobKey := by
  cases key with
  | none => cases found; rfl
  | some id =>
    rw [fetch] at found
    cases file : f id with
    | none => rw [file] at found; contradiction
    | some raw =>
      simp only [file,Option.bind_some] at found
      split at found
      · next hash =>
        cases ok : strip "blob" raw with
        | error => rw [ok] at found; contradiction
        | ok data =>
          rw [ok] at found
          cases found
          rw [← hash,tag_sound ok]
          rfl
      · contradiction

private theorem bucket {f q id m items} (edge : List.lookup (slot q) m = some id)
    (file : Backed f [] id (Tig.bucket items))
    (ok : readBucket (Tig.bucket items) (slot q) = .ok items) :
    Query.get f m q = some (items.lookup q) := by
  simp [Query.get,Query.contents,edge,disk_only file,file.2.1,ok,Except.toOption]

def Value (f : Probe.Files) (k : Option String) :=
  ∃ v, ∀ g, Extends f g → fetch g k = some v

theorem resolved {f id} (tree : TreeBacked f id) (q : String) :
    ∃ k, Query.lookupID f id q = some k ∧ Value f k := by
  obtain ⟨s,file,edges⟩ := tree
  rw [Query.by_id file.1 file.2.1 file.2.2]
  cases index : s.tree.lookup (slot q) with
  | none => exact ⟨none,by rw [Query.get,index]; rfl,none,fun _ _ => rfl⟩
  | some child =>
    obtain ⟨items,node,parse,_,links⟩ := edges _ (lookup_member index)
    refine ⟨items.lookup q,bucket index node parse,?_⟩
    cases path : items.lookup q with
    | none => exact ⟨none,fun _ _ => rfl⟩
    | some key =>
      obtain ⟨data,leaf⟩ := (links _ (lookup_member path)).2
      exact ⟨some data,fun _ grow => body (grow.backed leaf) (tag_exact _ _)⟩

theorem retained {f id} (tree : TreeBacked f id) (q : String) :
    ∃ v, readFile f id q = some v ∧ ∀ g, Extends f g → readFile g id q = some v := by
  obtain ⟨k,path,v,kept⟩ := resolved tree q
  exact ⟨v,by rw [readFile,path]; exact kept f (.refl f),fun g grow => by
    rw [readFile,Query.remembered tree grow,path]
    exact kept g grow⟩

-- There need not be a successful audit of any other part of the tree.
theorem observed {d j id q t data f} (h : Lookup.Looked d [] j id q t (.ok data))
    (stable : Probe.Stable d f t) : readFile f id q = some (some data) := by
  cases h with
  | read r s =>
    obtain ⟨left,right⟩ := stable.split r.walk s.walk
    cases r with
    | read _ x =>
      obtain ⟨raw,first,p⟩ := Scan.decoded x
      have root := first.observed left
      rw [readFile,Query.by_id (disk_only root) root.2.1 p]
      cases s with
      | read slotHit y c =>
        obtain ⟨mid,last⟩ := right.split y.walk c.walk
        obtain ⟨child,second,v⟩ := Scan.decoded y
        have node := second.observed mid
        have eq := (bucket_inverse v).1
        subst child
        rw [bucket slotHit node v]
        cases c with
        | read pathHit z =>
          obtain ⟨_,third,w⟩ := Scan.decoded z
          rw [pathHit]
          exact body (third.observed last) w

def reply : Option Bytes → Result Bytes
  | none => .error "unknown key"
  | some data => .ok data

private theorem answerChild {d items q t out f} (h : Lookup.Child d [] items q t out)
    (links : ∀ p ∈ items, BlobBacked f p.2) (files : Probe.Available d f t) :
    ∃ v, fetch f (items.lookup q) = some v ∧ out = reply v := by
  cases h with
  | absent miss => exact ⟨none,by rw [miss]; rfl,rfl⟩
  | read hit leaf =>
    obtain ⟨data,file⟩ := links _ (lookup_member hit)
    rw [hit]
    exact ⟨some data,body file (tag_exact _ _),leaf.available files file (tag_exact _ _)⟩

private theorem answerTree {d tree q t out f} (h : Lookup.Searched d [] tree q t out)
    (edges : Query.Linked f tree) (files : Probe.Available d f t) :
    ∃ v, (Query.get f tree q).bind (fetch f) = some v ∧ out = reply v := by
  cases h with
  | absent miss => exact ⟨none,by rw [Query.get,miss]; rfl,rfl⟩
  | failed hit r =>
    obtain ⟨_,obj,ok,_⟩ := edges _ (lookup_member hit)
    cases r.available files obj ok
  | read hit r c =>
    obtain ⟨items,obj,ok,_,links⟩ := edges _ (lookup_member hit)
    obtain ⟨first,last⟩ := files.split r.walk c.walk
    cases Except.ok.inj (r.available first obj ok)
    rw [bucket hit obj ok]
    exact answerChild c (fun p m => (links p m).2) last

theorem answered {d j id q t out f} (h : Lookup.Looked d [] j id q t out)
    (known : seen j id = true) (tree : TreeBacked f id) (files : Probe.Available d f t) :
    ∃ v, readFile f id q = some v ∧ out = reply v := by
  cases h with
  | failed r =>
    cases r with
    | absent no => rw [no] at known; contradiction
    | read _ x => exact False.elim (Probe.readable_root x files tree)
  | read r s =>
    obtain ⟨root,file,edges⟩ := tree
    obtain ⟨first,last⟩ := files.split r.walk s.walk
    cases r with
    | read _ x =>
      cases Except.ok.inj (x.root first file)
      rw [readFile,Query.by_id file.1 file.2.1 file.2.2]
      exact answerTree s edges last

end Tig.Contents
