import FlattenStep
import Choices
import Payloads

namespace Tig.Listing

theorem Manifest.walk {d v k t m} (h : Manifest d v k t m) : Probe.Walk d t := by
  obtain ⟨_,_,_,_,rfl,root,groups,_⟩ := h
  exact root.walk.join groups.walk

theorem walks {d v b x y t u w old ours theirs}
    (a : Manifest d v b t old) (l : Manifest d v x u ours)
    (r : Manifest d v y w theirs) : Probe.Walk d (t ++ (u ++ w)) :=
  a.walk.join (l.walk.join r.walk)

end Tig.Listing

namespace Tig.MergeImages
open PathEffects Listing

variable {b x y : Entries} {changes : Changes}

private theorem key {q p} (h : delta b x y q = some p) : p.1 = q := by
  unfold delta at h
  cases e : decision b x y q <;> simp [e] at h
  grind

theorem planned (ok : plan b x y = .ok changes) : Sorted changes := by
  have order : (domain b x y).Pairwise (fun i j => compare i j = .lt) :=
    Std.TreeSet.ordered_toList
  simp only [plan] at ok
  split at ok
  · cases ok
    apply List.Pairwise.filterMap _ _ order
    intro i j less p a r c
    rw [key a,key c]
    exact compareOfLessAndEq_eq_lt.mp less
  · contradiction

def Merged {α} (base ours theirs out : α) :=
  (ours = base ∧ out = theirs) ∨ ((theirs = base ∨ ours = theirs) ∧ out = ours)

private theorem side {a l r : Option String} {delta}
    (chosen : some delta = Choices.selected a l r) :
    Merged a l r (delta.getD l) := by
  rw [Choices.selected] at chosen
  by_cases same : l = r
  · subst r
    rw [Choices.identical] at chosen
    cases chosen
    exact .inr ⟨.inr rfl,rfl⟩
  by_cases keep : r = a
  · subst r
    rw [Choices.keep] at chosen
    cases chosen
    exact .inr ⟨.inl rfl,rfl⟩
  by_cases take : l = a
  · subst l
    rw [Choices.take (Ne.symm keep)] at chosen
    cases chosen
    exact .inl ⟨rfl,rfl⟩
  rw [Choices.conflict take keep same] at chosen
  contradiction

theorem decided (sorted : Sorted changes) (resolved : Choices.Resolved b x y changes) (q) :
    Merged (b.lookup q) (x.lookup q) (y.lookup q) (PathEffects.effect q (x.lookup q) changes) := by
  rw [PathEffects.selected (PathEffects.keys sorted)]
  exact side (resolved q)

def Outcome (g : Probe.Files) (base expected incoming receipt : String) :=
  ∀ q, ∃ a l r out, Query.lookupID g base q = some a ∧
    Query.lookupID g expected q = some l ∧ Query.lookupID g incoming q = some r ∧
    Query.lookupID g receipt q = some out ∧ Merged a l r out

-- All four queries must verify in the same post-install image. The
-- resolved-decision premise follows from the actual successful plan.
theorem installed {d v t u w base expected incoming receipt f g}
    (old : Manifest d v base t b) (ours : Manifest d v expected u x)
    (theirs : Manifest d v incoming w y) (ok : plan b x y = .ok changes)
    (stable : Probe.Stable d f (t ++ (u ++ w))) (grow : Extends f g)
    (edits : Payloads.Edits f g expected changes receipt) :
    Outcome g base expected incoming receipt := by
  obtain ⟨first,tail⟩ := stable.split old.walk (ours.walk.join theirs.walk)
  obtain ⟨second,third⟩ := tail.split ours.walk theirs.walk
  obtain ⟨a,_,past⟩ := old.exact first
  obtain ⟨l,_,left⟩ := ours.exact second
  obtain ⟨r,_,right⟩ := theirs.exact third
  intro q
  obtain ⟨val,before,after⟩ := edits q
  cases Option.some.inj (before.symm.trans (left q))
  exact ⟨_,_,_,_,(Query.remembered a grow q).trans (past q),
    (Query.remembered l grow q).trans (left q),(Query.remembered r grow q).trans (right q),
    after,decided (planned ok) (Choices.resolved ok) q⟩

private theorem lift {g a l r out av lv rv result}
    (choice : Merged a l r out)
    (old : Contents.fetch g a = some av) (left : Contents.fetch g l = some lv)
    (right : Contents.fetch g r = some rv) (final : Contents.fetch g out = some result) :
    Merged av lv rv result := by
  unfold Merged at *
  grind

theorem payloads {g base expected incoming receipt q a l r out}
    (ok : Outcome g base expected incoming receipt)
    (old : Contents.readFile g base q = some a)
    (left : Contents.readFile g expected q = some l)
    (right : Contents.readFile g incoming q = some r)
    (result : Contents.readFile g receipt q = some out) :
    Merged a l r out := by
  obtain ⟨_,_,_,_,u,v,w,z,choice⟩ := ok q
  rw [Contents.readFile,u,Option.bind_some] at old
  rw [Contents.readFile,v,Option.bind_some] at left
  rw [Contents.readFile,w,Option.bind_some] at right
  rw [Contents.readFile,z,Option.bind_some] at result
  exact lift choice old left right result

-- If all four trees are closed, the payload queries also exist.
theorem complete {g base expected incoming receipt}
    (ok : Outcome g base expected incoming receipt)
    (old : TreeBacked g base) (left : TreeBacked g expected)
    (right : TreeBacked g incoming) (result : TreeBacked g receipt) (q : String) :
    ∃ a l r out, Contents.readFile g base q = some a ∧
      Contents.readFile g expected q = some l ∧ Contents.readFile g incoming q = some r ∧
      Contents.readFile g receipt q = some out ∧ Merged a l r out := by
  obtain ⟨_,u,_⟩ := Contents.retained old q
  obtain ⟨_,v,_⟩ := Contents.retained left q
  obtain ⟨_,w,_⟩ := Contents.retained right q
  obtain ⟨_,z,_⟩ := Contents.retained result q
  exact ⟨_,_,_,_,u,v,w,z,payloads ok u v w z⟩

end Tig.MergeImages
