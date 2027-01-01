import Readability
import Main

namespace Tig

theorem Authenticated.same {f id a b} (left : Authenticated f id a)
    (right : Authenticated f id b) : a = b := by
  have eq := Option.some.inj (left.1.symm.trans right.1)
  have read := left.2.2
  rw [eq,right.2.2] at read
  exact (Except.ok.inj read).symm

-- A cache hit must decode to the very same snapshot as a disk read,
-- including when a branch adds another row naming an earlier snapshot.
theorem attach_complete {f cache rows} (known : Supported f cache)
    (good : Grounded f rows) :
    Probe.inspect f (attachRows cache (rows.map Prod.fst)) = .ok rows := by
  induction rows generalizing cache with
  | nil => rfl
  | cons pair rows ih =>
    obtain ⟨r,s⟩ := pair
    have auth : Authenticated f r.next s := good (r,s) (by simp)
    have ext : Supported f ((r.next,s)::cache) := by
      intro key t hit
      by_cases same : key = r.next
      · simp [same] at hit
        cases hit
        exact same.symm ▸ auth
      · simp [List.lookup,beq_eq_false_iff_ne.mpr same] at hit
        exact known _ _ hit
    have tail := ih ext (fun p mem => good p (List.mem_cons_of_mem _ mem))
    rw [List.map_cons,attachRows]
    cases hit : cache.lookup r.next with
    | none => exact Probe.chain (readable_root auth) (Probe.chain tail rfl)
    | some t =>
      have eq := (known _ _ hit).same auth
      subst t
      exact Probe.chain (Probe.inspect_pure f s) (Probe.chain tail rfl)

-- The View type carries the replay check. The disk condition also requires
-- a decoded, nonempty sealed journal and its exact authenticated targets.
def OnDisk (f : Probe.Files) (v : View) : Prop :=
  ∃ bytes, f "journal" = some bytes ∧
    readLog bytes = .ok (v.rows.map Prod.fst) ∧ Grounded f v.rows

theorem open_iff {f v} : Probe.inspect f openView = .ok v ↔ OnDisk f v := by
  constructor
  · intro read
    unfold openView at read
    obtain ⟨raw,get,rest⟩ := Probe.sequence read
    cases raw with
    | none => contradiction
    | some bytes =>
      obtain ⟨rs,decode,more⟩ := Probe.sequence rest
      rw [Probe.inspect_lift] at decode
      obtain ⟨bound,attach,done⟩ := Probe.sequence more
      obtain ⟨same,good⟩ := attach_exact (by simp [Supported]) attach
      split at done
      · cases done
        rw [Probe.inspect_get] at get
        exact ⟨bytes,Except.ok.inj get,same.symm ▸ decode,good⟩
      · contradiction
  · rintro ⟨bytes,get,decode,good⟩
    unfold openView
    apply Probe.chain ((Probe.inspect_get f "journal").trans (congrArg Except.ok get))
    apply Probe.chain ((Probe.inspect_lift f _).trans decode)
    apply Probe.chain (attach_complete (by simp [Supported]) good)
    rw [dif_pos v.checked]
    exact congrArg Except.ok v.create_self

-- This is the complete read plan passed by dispatch to repository for
-- 'recover'. No pre-opened View or successful cache lookup is assumed.
def recoverPlan : Probe Plan := do
  return .answer (← (fun v : View => do return jsonObject (← v.audit)) (← openView))

theorem dispatch_recover (path) : dispatch path ["recover"] =
    repository path false (fun _ => recoverPlan) := rfl

theorem recover_iff {f bytes} :
    Probe.inspect f recoverPlan = .ok (.answer bytes) ↔
      ∃ v, OnDisk f v ∧ (∀ e ∈ v.log, TreeBacked f e.next) ∧ bytes = jsonObject v.refs := by
  constructor
  · intro ok
    obtain ⟨v,start,rest⟩ := Probe.sequence ok
    obtain ⟨answer,query,done⟩ := Probe.sequence rest
    obtain ⟨refs,scan,body⟩ := Probe.sequence query
    cases body
    obtain ⟨rfl,all⟩ := audit_all scan
    cases done
    exact ⟨v,open_iff.mp start,all,rfl⟩
  · rintro ⟨v,disk,all,rfl⟩
    exact Probe.chain (open_iff.mpr disk) (Probe.chain (Probe.chain (audit_complete all) rfl) rfl)

theorem Probe.real_recover_iff {dir t f result bytes} (names : Probe.Names f)
    (run : Script.Runs (Probe.run dir recoverPlan) t result) (io : Probe.Reads dir f t) :
    result = .ok (.answer bytes) ↔
      ∃ v, OnDisk f v ∧ (∀ e ∈ v.log, TreeBacked f e.next) ∧ bytes = jsonObject v.refs := by
  rw [← Probe.reads_refine _ names run io]
  exact recover_iff

end Tig
