import Contents
import BuiltValues
import Production

namespace Tig.Payloads
open Numbered

def Saved (g : Probe.Files) (objects : Batch) := ∀ p ∈ objects, g p.1 = some p.2

def objects (raws : List Bytes) : Batch := raws.map fun raw => (address raw,raw)

-- The suffix need not be a set, and a successful reservation may
-- simply reuse an existing object without changing the pending batch.
theorem staged {d a xs b f g rest} (steps : Trial.Series d a xs b)
    (ok : Probe.Stable d f (xs.flatMap Trial.calls)) (fresh : Fresh f a)
    (grow : Extends (overlay f b) g) (endings : Saved g rest) :
    Saved g (objects (xs.map Trial.raw) ++ rest) := by
  induction steps with
  | nil => exact endings
  | @cons x xs last ran next ih =>
    obtain ⟨l,r⟩ := ok.split (Probe.walk ran) (Probe.series next).1
    obtain ⟨valid,_,file⟩ := l.reserve fresh ran
    rw [(Trial.proposed ran).1] at file
    have later := ((Probe.series next).2 f r valid).2.trans grow
    exact List.forall_mem_cons.mpr ⟨later _ _ (address_valid _) file,ih r valid grow⟩

def compile (patch : Patch) := (Trial.expected patch,objects (Trial.blobs patch))

def work (parsed : Option Patch) := parsed.map compile

theorem unpack {parsed changes files} (ok : work parsed = some (changes,files)) :
    ∃ edits, parsed = some edits ∧ compile edits = (changes,files) := by
  cases parsed with
  | none => contradiction
  | some edits => exact ⟨edits,rfl,Option.some.inj ok⟩

theorem stored {d a edits t changes b f g}
    (ran : Script.Runs ((stagePatch a edits).run d) t (.ok (changes,b)))
    (ok : Probe.Stable d f t) (fresh : Fresh f a) (grow : Extends (overlay f b) g) :
    ∃ files, compile edits = (changes,files) ∧ Saved g files := by
  obtain ⟨rfl,xs,steps,raw,rfl⟩ := Trial.staged ran
  refine ⟨_,rfl,?_⟩
  have saved := staged (rest := []) steps ok fresh grow (by simp [Saved])
  rw [raw,List.append_nil] at saved
  exact saved

-- Specify last-write semantics without naming IDs or buckets.
def update (q : String) (prior : Option Bytes) : Patch → Option Bytes
  | [] => prior
  | (path,data)::rest => update q (if q = path then data else prior) rest

theorem last_value (q prior) (patch : Patch) :
    update q prior patch = (patch.reverse.lookup q).getD prior := by
  induction patch generalizing prior with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨k,v⟩ := p
    rw [update,ih,List.reverse_cons,List.lookup_append]
    cases tail.reverse.lookup q <;> simp [List.lookup] <;> grind

private theorem ids (q) (patch : Patch) :
    ((Trial.expected patch).reverse.lookup q) =
      (patch.reverse.lookup q).map (fun v => v.map blobKey) := by
  suffices ∀ xs : Patch, (Trial.expected xs).lookup q =
      (xs.lookup q).map (fun v => v.map blobKey) by
    simpa [Trial.expected] using this patch.reverse
  intro xs
  induction xs with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨k,v⟩ := p
    change List.lookup q ((k,v.map blobKey)::Trial.expected tail) = _
    by_cases eq : q = k
    · simp [eq,List.lookup]
    · simp [List.lookup,beq_eq_false_iff_ne.mpr eq,ih]

def Edits (f g : Probe.Files) (expected : String) (changes : Changes) (receipt : String) :=
  ∀ q, ∃ v, Query.lookupID f expected q = some v ∧
    Query.lookupID g receipt q = some (PathEffects.effect q v changes)

theorem edited {f g expected receipt changes x y}
    (old : Authenticated f expected x) (new : Authenticated g receipt y)
    (built : BuiltValues.Changed f x.tree changes g y.tree) :
    Edits f g expected changes receipt := by
  intro q
  rw [Query.by_id old.1 old.2.1 old.2.2,Query.by_id new.1 new.2.1 new.2.2]
  exact built q

theorem result {f g expected receipt patch changes files}
    (plan : compile patch = (changes,files)) (closed : TreeBacked f expected)
    (grow : Extends f g) (saved : Saved g files) (edits : Edits f g expected changes receipt)
    (q : String) : ∃ prior, Contents.readFile f expected q = some prior ∧
      Contents.readFile g receipt q = some (update q prior patch) := by
  cases plan
  obtain ⟨key,path,prior,kept⟩ := Contents.resolved closed q
  obtain ⟨v,before,after⟩ := edits q
  cases Option.some.inj (before.symm.trans path)
  refine ⟨prior,by rw [Contents.readFile,before]; exact kept f (.refl f),?_⟩
  rw [Contents.readFile,after,PathEffects.effect,ids,last_value]
  cases hit : patch.reverse.lookup q with
  | none => exact kept g grow
  | some value =>
    cases value with
    | none => rfl
    | some data =>
      have mem : (q,some data) ∈ patch := List.mem_reverse.mp (lookup_member hit)
      have raw : tagged "blob" data ∈ Trial.blobs patch := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
      have stored := saved (blobKey data,tagged "blob" data) (List.mem_map.mpr ⟨_,raw,rfl⟩)
      exact Contents.body ⟨address_valid _,rfl,.inr ⟨rfl,stored⟩⟩ (tag_exact _ _)

end Tig.Payloads
