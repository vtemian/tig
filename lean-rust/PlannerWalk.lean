import Pointed
import MergeImages
import CandidateNames

namespace Tig.Probe
attribute [local instance] probeLaws

namespace Objects

theorem stage (batch raw) : Objects (Tig.stage batch raw) := by
  intro _ _ _ run
  obtain ⟨_,got,_⟩ := reserved run
  exact got.objects

theorem patch_stage (batch edits) : Objects (stagePatch batch edits) := by
  induction edits generalizing batch with
  | nil => exact done
  | cons pair tail ih =>
    rcases pair with ⟨key,_ | bytes⟩
    · rw [stagePatch]
      apply bind (ih _)
      rintro ⟨_,_⟩
      exact done
    · rw [stagePatch]
      apply bind (stage _ _)
      rintro ⟨_,_⟩
      apply bind (ih _)
      rintro ⟨_,_⟩
      exact done

theorem fetching (batch id) : Objects (fetch batch id) := by
  intro _ _ out run
  have got := fetched run
  cases out with
  | ok => exact Probed.objects got
  | error =>
    rcases got with bad | ⟨miss,_⟩
    · exact bad.objects
    · exact miss.objects

theorem prefetching (tree batch inputs change) : Objects (prefetch tree batch inputs change) := by
  simp only [prefetch,pure_bind]
  split
  · split
    · exact done
    · exact bind (fetching _ _) fun _ => done
  · exact done

theorem save (state part) : Objects (saveBucket state part) := by
  rcases state with ⟨tree,batch⟩
  rcases part with ⟨tag,items⟩
  simp only [saveBucket,pure_bind]
  split
  · exact done
  · apply bind (check _ _)
    intro _
    apply bind (stage _ _)
    rintro ⟨_,_⟩
    exact done

theorem edges (tree batch) : Objects (scanChildren tree batch) :=
  fun run => children (check_buckets run)

theorem review (v batch row g) : Objects (prepare v batch row g) := by
  intro _ _ _ run
  rcases Probe.review run with ⟨_,rfl,_⟩ | ⟨_,⟨_,_,fail⟩ | ⟨_,ok,_⟩⟩
  · exact .still
  · exact fail.objects
  · exact ok.objects

theorem edit (v : View) (name id other g b changes) :
    Objects (v.edit name id other g b changes) := by
  apply bind (root _ _)
  intro s
  apply bind (fold (prefetching _ _))
  intro cache
  apply bind lift
  intro dirty
  apply bind (fold save)
  rintro ⟨tree,more⟩
  apply bind (edges (sortedByKey tree) more)
  intro _
  apply bind (stage _ _)
  rintro ⟨key,pending⟩
  dsimp only
  split
  · exact fail
  · exact review _ _ _ _

theorem expect (v : View) (name id) : Objects (v.expect name id) := by
  unfold View.expect
  split
  · exact fail
  · split
    · exact fail
    · exact done

theorem patch (v : View) (name id parse) : Objects (v.patch name id parse) := by
  apply bind (expect _ _ _)
  intro _
  apply bind lift
  intro changes
  apply bind (patch_stage _ _)
  rintro ⟨_,_⟩
  exact edit _ _ _ _ _ _ _

theorem merging (v : View) (name id other g) : Objects (v.mergeInto name id other g) := by
  apply bind (expect _ _ _)
  intro _
  simp only [pure_bind]
  split
  · exact fail
  · exact bind lift fun _ => bind (entries _ _) fun _ =>
      bind (entries _ _) fun _ => bind (entries _ _) fun _ =>
        bind lift fun _ => edit _ _ _ _ _ _ _

end Objects

namespace Pointed
variable {dir : UInt32} {v : View} {name id other : String}
  {t : Trace} {q : Request} {g : Option String}

theorem patch {parse} (h : Pointed dir (v.patch name id parse) t q) :
    Precheck v name id = none ∧ ∃ edits, parse () = .ok edits ∧
      (Pointed dir (stagePatch [] edits) t q ∨
        ∃ xs pending later, t = xs.flatMap Numbered.Trial.calls ++ later ∧
          Numbered.Trial.Series dir [] xs pending ∧
          xs.map Numbered.Trial.raw = Numbered.Trial.blobs edits ∧
          Pointed dir (v.edit name id "" none pending (Numbered.Trial.expected edits)) later q) := by
  unfold View.patch View.expect at h
  unfold Precheck
  split at h
  · exact False.elim (failed h)
  · next valid =>
    rw [if_neg valid]
    split at h
    · exact False.elim (failed h)
    · next current =>
      rw [if_neg current]
      cases parsed : parse () with
      | error => rw [parsed] at h; exact False.elim (failed h)
      | ok edits =>
        rw [parsed] at h
        simp only [pure_bind,lift] at h
        refine ⟨rfl,edits,rfl,?_⟩
        rcases h.split with first | ⟨_,_,_,rfl,parsedStep,h⟩
        · exact False.elim (pure_result (r := .ok edits) first)
        cases parsedStep
        rcases h.split with first | ⟨⟨changes,pending⟩,left,right,rfl,read,tail⟩
        · exact .inl first
        obtain ⟨rfl,xs,series,raw,rfl⟩ := Numbered.Trial.staged read
        exact .inr ⟨xs,pending,right,rfl,series,raw,tail⟩

theorem merge_preflight (h : Pointed dir (v.mergeInto name id other g) t q) :
    Precheck v name id = none ∧ g.any (fun key => !hexWord 64 key) = false ∧
    (∃ shared, base v.log id other = .ok shared) ∧ Active dir t q := by
  have active := h.active (Objects.merging _ _ _ _ _)
  unfold View.mergeInto View.expect at h
  unfold Precheck
  split at h
  · exact False.elim (failed h)
  · next valid =>
    rw [if_neg valid]
    split at h
    · exact False.elim (failed h)
    · next current =>
      rw [if_neg current]
      simp only [pure_bind] at h
      split at h
      · exact False.elim (failed h)
      · next good =>
        cases chosen : base v.log id other with
        | error => rw [chosen] at h; exact False.elim (failed h)
        | ok shared => exact ⟨rfl,Bool.eq_false_iff.mpr good,⟨shared,rfl⟩,active⟩

-- The first unfinished manifest is identified together with all
-- earlier successes. An active edit requires all three manifest
-- walks and the exact change map returned by the planner.
def AtMerge (dir : UInt32) (v : View) (name shared id other : String) (g : Option String)
    (t : Trace) (q : Request) :=
  Pointed dir (v.entries shared) t q ∨
    ∃ b t₁ more, t = t₁ ++ more ∧ Listing.Manifest dir v shared t₁ b ∧
    (Pointed dir (v.entries id) more q ∨
      ∃ x t₂ rest, more = t₂ ++ rest ∧ Listing.Manifest dir v id t₂ x ∧
      (Pointed dir (v.entries other) rest q ∨
        ∃ y t₃ later changes, rest = t₃ ++ later ∧ Listing.Manifest dir v other t₃ y ∧
          plan b x y = .ok changes ∧ Choices.Resolved b x y changes ∧
          Pointed dir (v.edit name id other g [] changes) later q))

theorem merge (h : Pointed dir (v.mergeInto name id other g) t q) :
    Precheck v name id = none ∧ g.any (fun key => !hexWord 64 key) = false ∧
    ∃ shared, base v.log id other = .ok shared ∧ AtMerge dir v name shared id other g t q := by
  obtain ⟨pre,guard,⟨shared,chosen⟩,_⟩ := merge_preflight h
  refine ⟨pre,guard,shared,chosen,?_⟩
  have expect : v.expect name id = pure () := by
    unfold Precheck at pre
    unfold View.expect
    split at pre
    · contradiction
    · next valid =>
      rw [if_neg valid]
      split at pre
      · contradiction
      · next current => rw [if_neg current]
  simp only [View.mergeInto,expect,pure_bind,guard,Bool.false_eq_true,if_false,chosen] at h
  rcases h.split with early | ⟨_,_,_,rfl,baseRead,h⟩
  · exact False.elim early.pure_result
  cases baseRead
  rcases h.split with first | ⟨b,t₁,_,rfl,old,h⟩
  · exact .inl first
  refine .inr ⟨b,t₁,_,rfl,Listing.listed old,?_⟩
  rcases h.split with second | ⟨x,t₂,_,rfl,left,h⟩
  · exact .inl second
  refine .inr ⟨x,t₂,_,rfl,Listing.listed left,?_⟩
  rcases h.split with third | ⟨y,t₃,_,rfl,right,h⟩
  · exact .inl third
  rcases h.split with earlier | ⟨changes,_,later,rfl,selected,editing⟩
  · exact False.elim earlier.pure_result
  cases ok : plan b x y with
  | error => rw [ok] at selected; cases selected
  | ok m =>
    rw [ok] at selected
    cases selected
    exact .inr ⟨y,t₃,later,changes,rfl,Listing.listed right,ok,Choices.resolved ok,editing⟩

end Pointed
end Tig.Probe
