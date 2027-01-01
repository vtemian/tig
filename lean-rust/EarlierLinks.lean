import Origins

namespace Tig.Probe

theorem Probed.valid {dir b key t v} (got : Probed dir b key t (.ok v)) :
    hexWord 64 key = true := by
  generalize eq : Except.ok v = seen at got
  cases got <;> first | assumption | contradiction

-- Prefetch deliberately does no digest check. Even then every byte
-- in the cache can be recovered in any extending file image.
theorem Prefetched.inputs {dir tree b start xs t last f g}
    (steps : Prefetched dir b tree start xs t last) (stable : Stable dir f t)
    (grow : Extends (overlay f b) g) (old : ∀ p ∈ start, g p.1 = some p.2) :
    ∀ p ∈ last, g p.1 = some p.2 := by
  induction steps with
  | nil => exact old
  | absent _ _ ih | hit _ _ _ ih => exact ih stable old
  | read _ _ got rest ih =>
    obtain ⟨first,tail⟩ := stable.split (Probed.walk got) rest.walk
    exact ih tail (List.forall_mem_cons.mpr ⟨grow _ _ (Probed.valid got) (first.probe got),old⟩)

def Linked (f : Files) (e : String × String) :=
  ∀ raw items, f e.2 = some raw → readBucket raw e.1 = .ok items →
    ∀ p ∈ items, BlobBacked f p.2

def CheckedSlot (f : Files) (e : String × String) :=
  ∃ raw items, Backed f [] e.2 raw ∧ readBucket raw e.1 = .ok items

theorem inherited {f e} (old : BucketBacked f e) : Linked f e := by
  obtain ⟨items,obj,parse,_,all⟩ := old
  intro raw xs file check
  cases Option.some.inj (file.symm.trans (disk_only obj))
  cases Except.ok.inj (check.symm.trans parse)
  exact fun p h => (all p h).2

theorem combine {f} {tree : Entries} (checked : ∀ e ∈ tree, CheckedSlot f e)
    (links : ∀ e ∈ tree, Linked f e) : ∀ e ∈ tree, BucketBacked f e := by
  intro e h
  obtain ⟨raw,items,obj,parse⟩ := checked e h
  obtain ⟨rfl,_,ne,aligned⟩ := bucket_inverse parse
  exact ⟨items,obj,parse,ne,fun p hp =>
    ⟨aligned p hp,links e h _ _ (disk_only obj) parse p hp⟩⟩

-- A decoded child is backed by the overlay at the instant of the
-- check, hence also by a later immutable extension of that overlay.
theorem Decoded.backed {α dir b key t out f g} {parse : Bytes → Result α}
    (read : Decoded dir b key parse t (.ok out)) (stable : Stable dir f t)
    (grow : Extends (overlay f b) g) :
    ∃ raw, Backed g [] key raw ∧ parse raw = .ok out := by
  obtain ⟨raw,got,digest,parsed⟩ := read.success
  exact ⟨raw,⟨got.valid,digest,.inr ⟨rfl,grow _ _ got.valid (stable.probe got)⟩⟩,parsed⟩

theorem Children.links {α dir b xs t f g} {parse : String → Bytes → Result α}
    (steps : Children dir b parse xs t none) (stable : Stable dir f t)
    (grow : Extends (overlay f b) g) :
    ∀ p ∈ xs, ∃ raw value, Backed g [] p.2 raw ∧ parse p.1 raw = .ok value := by
  generalize eq : (none : Option String) = out at steps
  induction steps with
  | nil => simp
  | failed => contradiction
  | @step tag key xs l r body out read rest ih =>
    obtain ⟨first,tail⟩ := stable.split read.walk rest.walk
    obtain ⟨raw,file,parsed⟩ := read.backed first grow
    exact List.forall_mem_cons.mpr ⟨⟨raw,body,file,parsed⟩,ih tail eq⟩

theorem blob_links {dir b xs t f g} (steps : Children dir b blobs xs t none)
    (stable : Stable dir f t) (grow : Extends (overlay f b) g)
    {rest : Entries} (suffix : ∀ p ∈ rest, BlobBacked g p.2) :
    ∀ p ∈ xs ++ rest, BlobBacked g p.2 := by
  intro p h
  rcases List.mem_append.mp h with left | right
  · obtain ⟨_,bytes,obj,parse⟩ := steps.links stable grow p left
    exact ⟨bytes,tag_sound parse ▸ obj⟩
  · exact suffix p right

theorem bucket_links {dir b xs t f g} (steps : Children dir b buckets xs t none)
    (stable : Stable dir f t) (grow : Extends (overlay f b) g)
    {rest : Entries} (suffix : ∀ p ∈ rest, CheckedSlot g p) :
    ∀ p ∈ xs ++ rest, CheckedSlot g p := by
  intro p h
  rcases List.mem_append.mp h with left | right
  · exact steps.links stable grow p left
  · exact suffix p right

def SavedAt (f : Files) (tag : String) (entries : Entries) (id : String) :=
  ∀ raw items, f id = some raw → readBucket raw tag = .ok items →
    items = entries ∧ ∀ p ∈ items, BlobBacked f p.2

theorem linked {f dirty} (all : Outputs (SavedAt f) dirty) :
    Outputs (fun tag _ id => Linked f (tag,id)) dirty :=
  fun k m h ne raw items file parse => (all k m h ne raw items file parse).2

-- The final image need not coincide with the current overlay. Recover
-- the builder's exact entries by byte comparison and bounded decoding.
theorem Saved.outputs {dir tree b dirty t final last f g}
    (steps : Saved dir tree b dirty t final last) (stable : Stable dir f t)
    (fresh : Fresh f b) (grow : Extends (overlay f last) g) (limit : BoundedObjects g)
    {rest} (suffix : Outputs (SavedAt g) rest) :
    Outputs (SavedAt g) (dirty ++ rest) := by
  induction steps with
  | nil => exact suffix
  | erase _ ih => exact Outputs.erase.mpr (ih stable fresh grow)
  | @put tree b tag items rest checks calls tail key next final last ne children ran more ih =>
    obtain ⟨start,after⟩ := stable.split children.walk ((walk ran).join more.stage.1)
    obtain ⟨now,later⟩ := after.split (walk ran) more.stage.1
    obtain ⟨valid,keep,hit⟩ := now.reserve fresh ran
    have finish := (more.stage.2 f later valid).2.trans grow
    refine (Outputs.cons ne).mpr ⟨?_,ih later valid grow⟩
    have hash : key = address (bucket items) := (Numbered.Trial.proposed ran).1
    subst key
    intro raw m file parse
    have stored := finish _ _ (address_valid _) hit
    have same := Option.some.inj (file.symm.trans stored)
    have exactMap := bucket_equal utf8_injective ((bucket_inverse parse).1.symm.trans same)
      (by rw [← (bucket_inverse parse).1]; exact limit _ _ (address_valid _) file)
    rw [exactMap]
    refine ⟨rfl,?_⟩
    simpa using blob_links children start (keep.trans finish) (rest := []) (by simp)

end Tig.Probe
