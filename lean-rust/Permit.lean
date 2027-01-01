import TreeTrials

namespace Tig.Numbered.Permit
open Dictionary

-- specs/Lib.antt, row through authorize. Keep all four address fields
-- independent in the check, then derive them from the staging trace.
structure Layout where
  raw : Bytes
  kind : Nat
  tag : Nat
  edges : List Edge

structure Candidate where
  key : Nat
  calculated : Nat
  prior : Nat
  proposed : Nat
  kind : Nat
  tag : Nat
  edges : List Edge

def row (x : Candidate) :=
  if shape x.kind x.edges.length && x.edges.all (link x.kind x.tag)
  then Storage.stage x.key x.calculated x.prior x.proposed else 0

def permitted (next : Nat) (x : Candidate) :=
  if x.kind == 3 && x.key != next then false else row x != 0

def authorize (past : List Entry) (e : Entry) (required : Nat) (batch : List Candidate) :=
  if batch.all (permitted e.next) then decision past e required else 0

theorem wrong_root {past required xs} {x : Candidate} {e : Entry} (inside : x ∈ xs)
    (root : x.kind = 3) (wrong : x.key ≠ e.next) :
    authorize past e required xs = 0 := by
  have bad : permitted e.next x = false := by simp [permitted,root,wrong]
  unfold authorize
  split
  · next all => rw [List.all_eq_true.mp all x inside] at bad; contradiction
  · rfl

def ofTrial (a : Dictionary) (x : Trial) (m : Layout) : Candidate :=
  let k := a.code x.key
  ⟨k,a.code (address x.raw),if x.reused then k else 0,k,m.kind,m.tag,m.edges⟩

def Layout.Valid (next : String) (m : Layout) :=
  shape m.kind m.edges.length = true ∧ m.edges.all (link m.kind m.tag) = true ∧
  (m.kind = 3 → address m.raw = next)

theorem allowed {dir x next} {m : Layout} {a : Dictionary} (seed : a.Seeded) (ran : Trial.Ran dir x)
    (same : x.raw = m.raw) (valid : m.Valid next) :
    permitted (a.code next) (ofTrial a x m) = true := by
  have step : row (ofTrial a x m) = Trial.decision a x := by
    simp [row,ofTrial,valid.1,valid.2.1,Trial.decision]
  have ok : row (ofTrial a x m) ≠ 0 := by
    rw [step,Trial.decision_exact seed ran]
    split <;> decide
  unfold permitted
  rw [bne_iff_ne.mpr ok]
  by_cases root : m.kind = 3
  · have key := (Trial.proposed ran).1.trans ((congrArg address same).trans (valid.2.2 root))
    simp [ofTrial,key]
  · simp [ofTrial,root]

theorem rows {a : Dictionary} {dir before xs after next} (seed : a.Seeded)
    (series : Trial.Series dir before xs after) {ms : List Layout}
    (same : xs.map Trial.raw = ms.map Layout.raw) (valid : ∀ m ∈ ms, m.Valid next) :
    let batch := List.zipWith (ofTrial a) xs ms
    batch.map Candidate.key = xs.map (fun x => a.code x.key) ∧
      batch.all (permitted (a.code next)) = true := by
  induction series generalizing ms with
  | nil => cases ms <;> simp_all
  | @cons x xs last ran rest ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      obtain ⟨one,more⟩ := List.cons.inj same
      obtain ⟨keys,all⟩ := ih more (fun y h => valid y (.tail _ h))
      exact ⟨congrArg (List.cons (a.code x.key)) keys,by
        simp only [List.zipWith_cons_cons,List.all_cons,allowed seed ran one (valid m (.head _)),all,
          Bool.and_true]⟩

def entry (a : Index) (p : Proposal) :=
  number a (entries a p.prior.rows.reverse) p.event p.target.tree.length
    (p.row.seal (lastSeal "" (p.prior.rows.map Prod.fst)))

-- The candidate order is fixed by the command's bytes. Reuse changes
-- the prior field, never the number of entries to authorize.
def Passed (dir : UInt32) (t : Trace) (p : Proposal) (ms : List Layout) :=
  ∀ a : Dictionary, a.Seeded →
    ∃ (xs : List Trial) (b : Dictionary), Trial.Series dir [] xs p.batch ∧
      List.Sublist (xs.flatMap Trial.calls) t ∧ xs.map Trial.raw = ms.map Layout.raw ∧
      p.batch = (Trial.additions xs).reverse ∧ a.Keeps b ∧
      ∀ c, b.Keeps c → ∃ seed : c.Seeded,
        let i := c.index seed
        let past := entries i p.prior.rows.reverse
        let batch := List.zipWith (ofTrial c) xs ms
        batch.map (fun x => some x.key) = ms.map (fun m => c.lookup (utf8 (address m.raw))) ∧
        audit past = true ∧ authorize past (entry i p) (token i p.guardID) batch = 1

theorem passed {dir t} {p : Proposal} {ms : List Layout}
    (inside : Trial.Inside dir [] t p.batch (ms.map Layout.raw))
    (valid : ∀ m ∈ ms, m.Valid p.row.next) : Passed dir t p ms := by
  intro a seed
  obtain ⟨xs,series,same,calls⟩ := inside
  obtain ⟨kept,_⟩ := Trial.tagged seed series.all
  refine ⟨xs,_,series,calls,same,by simpa using series.batch,kept,fun c more => ?_⟩
  have sc := (seed.grow kept).grow more
  obtain ⟨keys,all⟩ := rows sc series same valid
  refine ⟨sc,?_,(proposal (c.index sc) p).1,?_⟩
  · change List.map (some ∘ Candidate.key) _ =
      List.map ((fun r => c.lookup (utf8 (address r))) ∘ Layout.raw) ms
    rw [← List.map_map,keys,← List.map_map (f := Layout.raw),← same,List.map_map,List.map_map]
    apply List.map_congr_left
    intro x h
    obtain ⟨i,hit⟩ := (a.extended (xs.map (fun y => utf8 y.key))).2 _ (List.mem_map_of_mem h)
    have named := Dictionary.named sc x.key (by
      intro blank
      have len := address_length x.raw
      rw [← (Trial.proposed (series.all x h)).1,blank] at len
      contradiction) ⟨i,more _ _ hit⟩
    simp only [Function.comp_apply,← (Trial.proposed (series.all x h)).1]
    exact named.assigned.1.symm
  · unfold authorize
    change (if (List.zipWith (ofTrial c) xs ms).all (permitted (c.code p.row.next))
      then _ else _) = _
    rw [if_pos all]
    exact (proposal (c.index sc) p).2

-- Children true appends the checked tag on both sides of each edge.
-- Children false has no snapshot edges. Bucket edges use each path.
def slots (dirty : Dirty) : List Layout :=
  dirty.filterMap fun p => if p.2.isEmpty then none else
    some ⟨bucket p.2,2,slotNumber p.1,p.2.map fun e => (pathSlot e.1,1,0)⟩

def layouts (raw : List Bytes) (dirty : Dirty) (s : Snapshot) : List Layout :=
  raw.map (fun b => ⟨b,1,0,[]⟩) ++ (slots dirty ++
    [⟨snapshot s,3,0,s.tree.map fun e => (slotNumber e.1,2,slotNumber e.1)⟩])

theorem built {dir t} {p : Proposal} {raw dirty s} (aligned : Aligned dirty)
    (hash : p.row.next = address (snapshot s))
    (inside : Trial.Inside dir [] t p.batch (raw ++ (Trial.buckets dirty ++ [snapshot s]))) :
    Passed dir t p (layouts raw dirty s) := by
  apply passed
  · have eq : (slots dirty).map Layout.raw = Trial.buckets dirty := by
      unfold slots Trial.buckets
      rw [List.map_filterMap]
      congr 1
      funext part
      dsimp only [Function.comp_apply]
      split <;> rfl
    simpa [layouts,eq,Function.comp_def] using inside
  · intro m mem
    simp only [layouts,List.mem_append,List.mem_map,List.mem_singleton] at mem
    rcases mem with ⟨b,_,rfl⟩ | middle | rfl
    · simp [Layout.Valid,shape]
    · obtain ⟨part,h,done⟩ := List.mem_filterMap.mp middle
      split at done
      · contradiction
      · next ne =>
        cases done
        simp at ne
        simp only [Layout.Valid,List.length_map,List.all_eq_true,List.forall_mem_map]
        refine ⟨by simp [shape,ne],fun item hp => ?_,by simp⟩
        simp [link,← slot_number,aligned part h item hp]
    · simp [Layout.Valid,shape,List.all_eq_true,link,hash]

theorem patch {dir v name id parse t p}
    (run : Script.Runs ((View.patch v name id parse).run dir) t (.ok p)) :
    ∃ edits dirty tree, parse () = .ok edits ∧
      Passed dir t p (layouts (Trial.blobs edits) dirty ⟨id,"",sortedByKey tree⟩) := by
  obtain ⟨edits,dirty,tree,parsed,aligned,hash,inside⟩ := Trial.patch run
  exact ⟨edits,dirty,tree,parsed,built aligned hash inside⟩

theorem merge {dir v name id incoming g t p}
    (run : Script.Runs ((View.mergeInto v name id incoming g).run dir) t (.ok p)) :
    ∃ dirty tree, Passed dir t p (layouts [] dirty ⟨id,incoming,sortedByKey tree⟩) := by
  obtain ⟨dirty,tree,aligned,hash,inside⟩ := Trial.merge run
  exact ⟨dirty,tree,built aligned hash inside⟩

theorem genesis {dir t p} (run : Script.Runs (Tig.init.run dir) t (.ok p)) :
    Passed dir t p (layouts [] [] {}) :=
  built (by simp [Aligned]) (Trial.genesis run).1 (Trial.genesis run).2

theorem branch {dir v name id t p} (run : Script.Runs ((fork v name id).run dir) t (.ok p)) :
    Passed dir t p [] :=
  passed (Trial.branch run).2.2 (by simp)

end Tig.Numbered.Permit
