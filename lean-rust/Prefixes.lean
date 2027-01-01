import Production
import Reserving

namespace Tig.Numbered.Grant
open Graph Dictionary

structure Prefix (a : Dictionary) (f g : Probe.Files) (base : Db) (b : Batch)
    (prior : List Permit.Candidate) (db : Db) : Prop where
  fresh : Fresh f b
  backed : Layers.Backed (a.available (overlay f b)) db
  live : Live a (overlay f b) db
  grows : Grows base db
  prepared : Prepared (a.codec g) base prior db

theorem start {a : Dictionary} {f g} (rs : List Entry) (grow : Extends f g)
    (valid : Layers.Backed (a.available f) (Layers.index (a.available f) (a.codec g) rs)) :
    let base := Layers.index (a.available f) (a.codec g) rs
    Prefix a f g base [] [] base :=
  ⟨Fresh.empty _,valid,initial grow _,fun _ _ => rfl,.done⟩

theorem advance {a : Dictionary} {dir f g base db prior x m}
    (ran : Trial.Ran dir x) (named : a.Named x.key) (stable : Probe.Stable dir f x.calls)
    (grow : Extends (overlay f x.after) g)
    (old : Prefix a f g base x.before prior db)
    (same : x.raw = m.raw) (shape : Matches a g db m) :
    let new := next a g db x.key
    new (a.code x.key) = a.code x.key ∧
      Prefix a f g base x.after (prior ++ [Permit.ofTrial a x m]) new := by
  obtain ⟨hit,backed,made,live⟩ := staged ran named (stable.reservation ran) old.fresh
    grow old.backed old.prepared same shape
  refine ⟨hit,(stable.reserve old.fresh ran).1,backed,live old.live,?_,made⟩
  intro i nz
  have kept := old.grows i nz
  exact (Graph.extend _ _ _ _ _ (kept.symm ▸ nz)).trans kept

def blob (raw : Bytes) : Permit.Layout := ⟨raw,1,0,[]⟩

-- Use the very file just reserved, including a cache hit on a
-- duplicate payload. The codec parser determines all layout fields.
theorem matches_blob {a : Dictionary} {dir f g db x}
    (ran : Trial.Ran dir x) (named : a.Named x.key) (stable : Probe.Stable dir f x.calls)
    (fresh : Fresh f x.before) (grow : Extends (overlay f x.after) g)
    (encoded : ∃ payload, x.raw = tagged "blob" payload) :
    Matches a g db (blob x.raw) := by
  have src : a.Source (overlay f x.after) x.key x.raw :=
    ⟨named,(Trial.proposed ran).1.symm,(stable.reserve fresh ran).2.2⟩
  have leaf : a.Leaf (overlay f x.after) x.key := by
    obtain ⟨data,h⟩ := encoded
    exact ⟨data,h ▸ src⟩
  have decoded := (src.info grow).symm.trans (leaf.info grow)
  simp [Matches,blob,decoded]

theorem files {a : Dictionary} {dir f g before xs after}
    (series : Trial.Series dir before xs after)
    (names : ∀ x ∈ xs, a.Named x.key) (encoded : ∀ x ∈ xs, ∃ data, x.raw = tagged "blob" data)
    (stable : Probe.Stable dir f (xs.flatMap Trial.calls)) (grow : Extends (overlay f after) g)
    {base db prior} (old : Prefix a f g base before prior db) :
    ∃ new, Prefix a f g base after
      (prior ++ List.zipWith (Permit.ofTrial a) xs (xs.map (blob ∘ Trial.raw))) new := by
  induction series generalizing db prior with
  | nil => exact ⟨db,by simpa using old⟩
  | @cons x xs last ran rest ih =>
    rw [List.flatMap_cons] at stable
    obtain ⟨first,tail⟩ := stable.split (Probe.walk ran) (Probe.series rest).1
    have fresh := (first.reserve old.fresh ran).1
    have extended := ((Probe.series rest).2 f tail fresh).2.trans grow
    have name := names x (.head _)
    have layout := matches_blob (db := db) ran name first old.fresh extended (encoded x (.head _))
    have step := (advance ran name first extended old rfl layout).2
    obtain ⟨new,done⟩ := ih (fun y h => names y (.tail _ h)) (fun y h => encoded y (.tail _ h))
      tail grow step
    exact ⟨new,by simpa only [List.append_assoc,List.singleton_append,List.map_cons,
      Function.comp_apply,List.zipWith_cons_cons] using done⟩

theorem registered {a : Dictionary} {dir xs} (seed : a.Seeded) (ran : ∀ x ∈ xs, Trial.Ran dir x)
    {c : Dictionary} (keep : (Trial.number a xs).Keeps c) : ∀ x ∈ xs, c.Named x.key := by
  intro x mem
  have nonempty : x.key ≠ "" := by
    intro blank
    have len := address_length x.raw
    rw [← (Trial.proposed (ran x mem)).1,blank] at len
    contradiction
  obtain ⟨old,all⟩ := a.extended (xs.map (fun y => utf8 y.key))
  exact (Dictionary.named (seed.grow old) _ nonempty (all _ (List.mem_map_of_mem mem))).keep keep

-- Derive the witness from stagePatch. No deletion consumes a row.
-- The result can use any later dictionary covering the remaining tree.
theorem patch_files {dir before edits t changes after f g}
    (run : Script.Runs ((stagePatch before edits).run dir) t (.ok (changes,after)))
    (stable : Probe.Stable dir f t) (grow : Extends (overlay f after) g)
    (a : Dictionary) (seed : a.Seeded) :
    ∃ xs d, a.Keeps d ∧ Trial.Series dir before xs after ∧ t = xs.flatMap Trial.calls ∧
      xs.map Trial.raw = Trial.blobs edits ∧
      ∀ c, d.Keeps c → ∀ base db prior, Prefix c f g base before prior db →
        ∃ new, Prefix c f g base after
          (prior ++ List.zipWith (Permit.ofTrial c) xs ((Trial.blobs edits).map blob)) new := by
  obtain ⟨_,xs,series,same,rfl⟩ := Trial.staged run
  refine ⟨xs,Trial.number a xs,(Trial.tagged seed series.all).1,series,rfl,same,?_⟩
  intro c keep base db prior old
  have encoded (x) (mem : x ∈ xs) : ∃ data, x.raw = tagged "blob" data := by
    have hit := List.mem_map_of_mem (f := Trial.raw) mem
    rw [same] at hit
    obtain ⟨⟨_,_ | data⟩,_,eq⟩ := List.mem_filterMap.mp hit
    · contradiction
    · exact ⟨data,(Option.some.inj eq).symm⟩
  rw [← same,List.map_map]
  exact files series (registered seed series.all keep) encoded stable grow old

end Tig.Numbered.Grant
