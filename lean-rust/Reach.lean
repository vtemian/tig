import StoredHistory
import EarlierLinks

namespace Tig.Scan
open Probe Continuity

-- This is a physical load at the given descriptor, without a batch
-- overlay. Keep both surrounding walks for later restriction of stability.
def Read (dir : UInt32) (t : Trace) (id : String) (raw : Bytes) :=
  ∃ l m r, t = l ++ m ++ r ∧ Walk dir l ∧
    Script.Runs ((get id).run dir) m (.ok (some raw)) ∧ Walk dir r ∧
    hexWord 64 id = true ∧ address raw = id

theorem physical {dir t id raw} (got : Probed dir [] id t (.ok (some raw))) :
    Script.Runs ((get id).run dir) t (.ok (some raw)) := by
  generalize eq : Except.ok (some raw) = seen at got
  cases got with
  | cached _ impossible => contradiction
  | opened fd r cl valid miss opened =>
    split at eq
    · contradiction
    · next good =>
      cases eq
      simp only [Probe.get,Probe.run,Bind.bind,Script.thenDo,Script.call,Pure.pure]
      apply Script.Runs.ask
      simp [opened]
      exact .ask (.ask (by simp [good]; exact .done _))
  | _ => cases eq

theorem read {dir l m r id raw} (left : Walk dir l)
    (ok : Script.Runs ((loadObject [] id).run dir) m (.ok raw)) (right : Walk dir r) :
    Read dir (l ++ m ++ r) id raw := by
  obtain ⟨(_ | (_ | bytes)),got,same⟩ := read_object ok
  · contradiction
  · contradiction
  change Except.ok raw = verified id bytes at same
  unfold verified at same
  split at same
  · next hash => cases same; exact ⟨l,m,r,rfl,left,physical got,right,got.valid,hash⟩
  · contradiction

theorem decoded {α dir t id a} {parse : Bytes → Result α} (ok : Decoded dir [] id parse t (.ok a)) :
    ∃ raw, Read dir t id raw ∧ parse raw = .ok a := by
  obtain ⟨raw,got,digest,parsed⟩ := ok.success
  exact ⟨raw,⟨[],t,[],by simp,.still,physical got,.still,got.valid,digest⟩,parsed⟩

theorem Read.observed {dir t id raw f} (h : Read dir t id raw) (stable : Stable dir f t) :
    Backed f [] id raw := by
  obtain ⟨l,m,r,eq,left,ran,right,valid,digest⟩ := h
  exact ⟨valid,digest,.inr ⟨rfl,stable l m r eq left right _ _ valid ran⟩⟩

def Blob (dir : UInt32) (t : Trace) (id : String) :=
  ∃ raw data, Read dir t id raw ∧ strip "blob" raw = .ok data

def Bucket (dir : UInt32) (t : Trace) (e : String × String) :=
  ∃ raw items, Read dir t e.2 raw ∧ readBucket raw e.1 = .ok items ∧
    ∀ p ∈ items, Blob dir t p.2

def Root (dir : UInt32) (t : Trace) (id : String) :=
  ∃ raw s, Read dir t id raw ∧ readSnapshot raw = .ok s ∧ ∀ e ∈ s.tree, Bucket dir t e

theorem every {α : Type} {P Q : α → Prop} {xs : List α}
    (lift : ∀ p, P p → Q p) (all : ∀ p ∈ xs, P p) : ∀ p ∈ xs, Q p :=
  fun p h => lift p (all p h)

theorem Blob.backed {dir t f id} (ok : Blob dir t id) (stable : Stable dir f t) :
    BlobBacked f id := by
  obtain ⟨raw,data,file,parsed⟩ := ok
  rw [tag_sound parsed] at file
  exact ⟨data,file.observed stable⟩

theorem Bucket.backed {dir t f e} (ok : Bucket dir t e) (stable : Stable dir f t) :
    BucketBacked f e := by
  obtain ⟨raw,items,file,parsed,children⟩ := ok
  obtain ⟨rfl,_,ne,all⟩ := bucket_inverse parsed
  exact ⟨items,file.observed stable,parsed,ne,fun p h => ⟨all p h,(children p h).backed stable⟩⟩

theorem Root.backed {dir t f id} (ok : Root dir t id) (stable : Stable dir f t) :
    TreeBacked f id := by
  obtain ⟨raw,s,file,parsed,children⟩ := ok
  rw [(snapshot_inverse parsed).1] at file parsed
  have obj := file.observed stable
  exact ⟨s,⟨disk_only obj,obj.2.1,parsed⟩,every (fun _ h => Bucket.backed h stable) children⟩

def published (id : String) (prior : Bool) (rs : List Row) :=
  prior || rs.any (·.next == id)

theorem recovered {dir t f rs}
    (all : ∀ id, published id false rs = true → Root dir t id) (stable : Stable dir f t) :
    Closed f rs := by
  intro r mem
  exact (all r.next (by simp [published,List.any_eq_true]; exact ⟨r,mem,rfl⟩)).backed stable

theorem keep_blob {f g id} (grow : Extends f g) (old : BlobBacked f id) :
    BlobBacked g id := by
  obtain ⟨data,obj⟩ := old
  exact ⟨data,grow.backed obj⟩

theorem last (id prior rs) (r : Row) :
    published id prior (rs ++ [r]) = if r.next == id then true else published id prior rs := by
  cases hit : r.next == id <;> simp [published,hit]

theorem append {f rs r} (old : Closed f rs) (next : TreeBacked f (Row.next r)) :
    Closed f (rs ++ [r]) := by
  intro e mem
  rcases List.mem_append.mp mem with h | h
  · exact old e h
  · cases List.mem_singleton.mp h; exact next

theorem branch {f g rs} {r : Row} (old : Closed f rs) (grow : Extends f g)
    (pub : published r.next false rs = true) : Closed g (rs ++ [r]) := by
  have retained := old.grow grow
  apply append retained
  simp only [published,Bool.false_or,List.any_eq_true] at pub
  obtain ⟨e,mem,hit⟩ := pub
  exact (eq_of_beq hit) ▸ retained e mem

theorem initialized {f : Files} (r : Row) (digest : r.next = address (snapshot {}))
    (present : f r.next = some (snapshot {})) : Closed f [r] := by
  have blank := short_strings "" (by decide)
  intro e h
  cases List.mem_singleton.mp h
  exact ⟨{},⟨present,digest.symm,snapshot_exact {} blank blank rfl (by simp [Ordered])⟩,by simp⟩

end Tig.Scan
