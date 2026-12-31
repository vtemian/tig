import Unicode

namespace Tig

-- Replay is newest first. The prior suffix succeeded and the next event did not.
def BadRow (j : Journal) :=
  ∃ later e prior, j = later ++ e :: prior ∧ replay prior = true ∧ check prior e none ≠ .accept

theorem first_bad {j} (h : replay j = false) : BadRow j := by
  induction j with
  | nil => contradiction
  | cons e past ih =>
    by_cases prior : replay past = true
    · refine ⟨[],e,past,rfl,prior,fun ok => ?_⟩
      rw [accepted ok prior] at h
      contradiction
    · obtain ⟨later,row,rest,eq,valid,wrong⟩ := ih (Bool.eq_false_iff.mpr prior)
      exact ⟨e::later,row,rest,congrArg (List.cons e) eq,valid,wrong⟩

private theorem stopped {α β} {f e} {p : Probe α} {k : α → Probe β}
    (bad : Probe.inspect f (p >>= k) = .error e) :
    Probe.inspect f p = .error e ∨
      ∃ a, Probe.inspect f p = .ok a ∧ Probe.inspect f (k a) = .error e := by
  rw [Probe.inspect_bind] at bad
  cases h : Probe.inspect f p with
  | error msg => rw [h] at bad; cases bad; exact .inl rfl
  | ok a => exact .inr ⟨a,rfl,by rw [h] at bad; exact bad⟩

-- A cache miss at the first occurrence of a published target.
theorem failed_attach {f cache rows e}
    (bad : Probe.inspect f (attachRows cache rows) = .error e) :
    ∃ before r more, rows = before ++ r :: more ∧ cache.lookup r.next = none ∧
      r.next ∉ before.map Row.next ∧ Probe.inspect f (loadSnapshot [] r.next) = .error e := by
  induction rows generalizing cache with
  | nil => contradiction
  | cons r rs ih =>
    rw [attachRows] at bad
    cases hit : cache.lookup r.next <;> rw [hit] at bad <;>
      rcases stopped bad with failure | ⟨s,_,rest⟩
    · exact ⟨[],r,rs,rfl,hit,by simp,failure⟩
    case some.inl => contradiction
    all_goals
      rcases stopped rest with tail | ⟨_,_,done⟩
      · obtain ⟨pre,row,more,eq,miss,absent,why⟩ := ih tail
        have ne : row.next ≠ r.next := by
          intro same
          simp [same] at miss
        simp only [List.lookup,beq_eq_false_iff_ne.mpr ne] at miss
        exact ⟨r::pre,row,more,congrArg (List.cons r) eq,miss,by simp [ne,absent],why⟩
      · contradiction

inductive Unloaded (f : Probe.Files) : String → Prop where
  | missing : f "journal" = none → Unloaded f "missing journal"
  | journal {raw e} : f "journal" = some raw → readLog raw = .error e → Unloaded f e
  | target {raw e} {before : List Row} {row : Row} {more : List Row} :
    f "journal" = some raw → readLog raw = .ok (before ++ row :: more) →
    row.next ∉ before.map Row.next → Probe.inspect f (loadSnapshot [] row.next) = .error e →
    Unloaded f e
  | replay {raw} {rows : List BoundRow} :
    f "journal" = some raw → readLog raw = .ok (rows.map Prod.fst) →
    Grounded f rows → BadRow (events rows) → Unloaded f "journal rejected"

theorem load_failure {f e} (bad : Probe.inspect f openView = .error e) : Unloaded f e := by
  unfold openView at bad
  rcases stopped bad with fail | ⟨raw,get,rest⟩
  · rw [Probe.inspect_get] at fail; contradiction
  have file := Except.ok.inj ((Probe.inspect_get f "journal").symm.trans get)
  cases raw with
  | none => cases rest; exact .missing file
  | some bytes =>
    rcases stopped rest with fail | ⟨rows,read,tail⟩
    · rw [Probe.inspect_lift] at fail; exact .journal file fail
    rw [Probe.inspect_lift] at read
    rcases stopped tail with fail | ⟨bound,attach,done⟩
    · obtain ⟨before,row,more,rfl,_,fresh,why⟩ := failed_attach fail
      exact .target file read fresh why
    obtain ⟨same,good⟩ := attach_exact (by simp [Supported]) attach
    split at done
    · contradiction
    · next rejected =>
      cases done
      exact .replay file (by rw [same]; exact read) good (first_bad (Bool.eq_false_iff.mpr rejected))

namespace Audit

-- Every saved visited set comes from the actual successful prefix.
def Reached {α} (f : Probe.Files) (step : Visited → α → Probe Visited)
    (start : Visited) (xs : List α) (x : α) (state : Visited) :=
  ∃ before more, xs = before ++ x :: more ∧ Probe.inspect f (before.foldlM step start) = .ok state

private theorem at_failure {α} {f e start} {step : Visited → α → Probe Visited} {xs : List α}
    (bad : Probe.inspect f (xs.foldlM step start) = .error e) :
    ∃ x state, Reached f step start xs x state ∧ Probe.inspect f (step state x) = .error e := by
  induction xs generalizing start with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldlM_cons] at bad
    rcases stopped bad with fail | ⟨next,ok,more⟩
    · exact ⟨x,start,⟨[],xs,rfl,rfl⟩,fail⟩
    · obtain ⟨item,state,⟨pre,tail,eq,done⟩,failure⟩ := ih more
      refine ⟨item,state,⟨x::pre,tail,congrArg (List.cons x) eq,?_⟩,failure⟩
      rw [List.foldlM_cons]
      exact Probe.chain ok done

def FailedSlots (f : Probe.Files) (start : Visited) (tree : Entries) (e : String) :=
  ∃ edge state, Reached f visitBucket start tree edge state ∧ state.buckets.contains edge ≠ true ∧
    (Probe.inspect f (child [] edge.1 edge.2) = .error e ∨
      ∃ items item prev, Probe.inspect f (child [] edge.1 edge.2) = .ok items ∧
        Reached f visitBlob { state with buckets := edge :: state.buckets } items item prev ∧
        prev.blobs.contains item.2 ≠ true ∧ Probe.inspect f (payload [] item.2) = .error e)

theorem failed_slots {f start e} {tree : Entries}
    (bad : Probe.inspect f (tree.foldlM visitBucket start) = .error e) : FailedSlots f start tree e := by
  obtain ⟨edge,state,atEdge,failed⟩ := at_failure bad
  unfold visitBucket at failed
  split at failed
  · contradiction
  · next miss =>
    refine ⟨edge,state,atEdge,miss,?_⟩
    rcases stopped failed with no | ⟨_,_,tail⟩
    · contradiction
    rcases stopped tail with childBad | ⟨items,read,more⟩
    · exact .inl childBad
    obtain ⟨item,prev,atItem,blob⟩ := at_failure more
    unfold visitBlob at blob
    split at blob
    · contradiction
    · next absent =>
      refine .inr ⟨items,item,prev,read,atItem,absent,?_⟩
      rcases stopped blob with no | ⟨_,_,rest⟩
      · contradiction
      rcases stopped rest with failed | ⟨_,_,done⟩
      · exact failed
      · contradiction

def Damaged (f : Probe.Files) (v : View) (e : String) :=
  ∃ id state, seen v.log id = true ∧
    Reached f (fun prev key => do
      let s ← v.root key
      s.tree.foldlM visitBucket prev) {} (unique (v.log.map Event.next)) id state ∧
    (Probe.inspect f (loadSnapshot [] id) = .error e ∨
      ∃ s, Authenticated f id s ∧ FailedSlots f state s.tree e)

end Audit

theorem failed_audit {f v e} (bad : Probe.inspect f (View.audit v) = .error e) :
    Audit.Damaged f v e := by
  unfold View.audit at bad
  rcases stopped bad with scan | ⟨_,_,done⟩
  · obtain ⟨key,state,atRoot,fail⟩ := Audit.at_failure scan
    have mem : key ∈ v.log.map Event.next := by
      obtain ⟨pre,rest,eq,_⟩ := atRoot
      apply unique_source
      rw [eq]
      simp
    obtain ⟨row,member,rfl⟩ := List.mem_map.mp mem
    have pub : seen v.log row.next = true := List.any_eq_true.mpr ⟨row,member,by simp⟩
    refine ⟨row.next,state,pub,atRoot,?_⟩
    rcases stopped fail with root | ⟨s,root,slots⟩
    · exact .inl (by simpa [View.root,pub] using root)
    · exact .inr ⟨s,snapshot_auth (by simpa [View.root,pub] using root),Audit.failed_slots slots⟩
  · contradiction

theorem recovery_failure {dir t f e}
    (run : Script.Runs (Probe.run dir recoverPlan) t (.error e)) (io : Probe.Attempt dir f t) :
    (Probe.Missing e ∧ ∃ pre last, t = pre ++ last ∧ Probe.Reads dir f pre ∧ Probe.Failure dir last) ∨
      Unloaded f e ∨ ∃ v, OnDisk f v ∧ Audit.Damaged f v e := by
  rcases Probe.attempted (names_consistent f) run io with ⟨_,bad⟩ | ⟨_,pre,last,eq,why,rfl,h,k⟩
  · unfold recoverPlan at bad
    rcases stopped bad with fail | ⟨v,opened,tail⟩
    · exact .inr (.inl (load_failure fail))
    rcases stopped tail with failed | ⟨_,_,done⟩
    · rcases stopped failed with scan | ⟨_,_,done⟩
      · exact .inr (.inr ⟨v,open_iff.mp opened,failed_audit scan⟩)
      · contradiction
    · contradiction
  · cases eq
    exact .inl ⟨why,pre,last,rfl,h,k⟩

end Tig
