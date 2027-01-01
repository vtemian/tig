import WireOpening

namespace Tig.Numbered.WireCache
open Correspondence WireIndex WireFrame

variable {a b c source : Dictionary} {dir : UInt32} {batch : Batch}
  {rs initial : List Entry} {table : Table} {ids : List Nat} {t u : Trace}
  {es rest : List WireEvent} {e : WireEvent} {r : Entry} {first prev footer : Bytes}

theorem wire_next (h : RowFields a es (e::rest) rs prev) : Listed e.next es := by
  obtain ⟨_,eq,_⟩ := align h
  exact List.mem_map.mpr ⟨e,List.mem_reverse.mp (by rw [eq]; simp),rfl⟩

theorem Cached.lift (h : Cached a dir batch rs table ids t) (keep : a.Keeps b) :
    Cached b dir batch rs table ids t := by
  induction h with
  | cold => exact .cold
  | hit r _ hit ih => exact .hit r ih hit
  | read r id _ miss key got ih =>
    exact .read r id ih miss (keep _ _ key) (Access.retarget keep got)

-- Only new entries are cached. They are stored newest first, so that
-- rs ++ initial.reverse is exactly the list passed to recovery.
structure StepFields (a : Dictionary) (n : Nat) (prev : Bytes) (e : WireEvent) (r : Entry) : Prop where
  name : a.lookup e.name = some r.name
  expected : a.lookup e.expected = some r.expected
  next : a.lookup e.next = some r.next
  seq : r.seq = n + 1
  previous : a.lookup prev = some r.previous
  stamp : a.lookup e.stamp = some r.stamp
  calculated : a.lookup e.calculated = some r.calculated

inductive From (a : Dictionary) (initial : List Entry) (first : Bytes) (es : List WireEvent) :
    List WireEvent → List Entry → Bytes → Prop where
  | start : From a initial first es es [] first
  | step {e tail rs prev r} : From a initial first es (e::tail) rs prev →
      StepFields a (initial.length + rs.length) prev e r →
      From a initial first es tail (r::rs) e.stamp

def finalStamp (first : Bytes) (events : List WireEvent) :=
  events.foldl (fun _ x => x.stamp) first

theorem From.progress (h : From a initial first es rest rs prev) :
    finalStamp prev rest = finalStamp first es ∧ rs.length + rest.length = es.length := by
  induction h with
  | start => simp
  | step _ _ ih =>
    exact ⟨ih.1,by simp only [List.length_cons] at *; omega⟩

theorem From.lift (h : From a initial first es rest rs prev) (keep : a.Keeps b) :
    From b initial first es rest rs prev := by
  induction h with
  | start => exact .start
  | step _ p ih =>
    exact .step ih ⟨keep _ _ p.name, keep _ _ p.expected, keep _ _ p.next, p.seq,
      keep _ _ p.previous, keep _ _ p.stamp, keep _ _ p.calculated⟩

theorem blank (h : RowFields a es rest rs prev) : From a [] [] es rest rs.reverse prev := by
  induction h with
  | start => exact .start
  | step r _ nm was next seq prior stamp tagged ih =>
    rw [List.reverse_append]
    exact .step ih ⟨nm,was,next,by simpa using seq,prior,stamp,tagged⟩

structure Progress (source a : Dictionary) (dir : UInt32) (batch : Batch)
    (initial : List Entry) (first : Bytes) (es rest : List WireEvent)
    (rs : List Entry) (prev : Bytes) (table : Table) (ids : List Nat) (t : Trace) : Prop where
  grew : source.Keeps a
  fields : From a initial first es rest rs prev
  cache : Cached a dir batch rs table ids t

theorem Progress.start (source dir batch initial first es) :
    Progress source source dir batch initial first es es [] first (fun _ => none) [] [] :=
  ⟨fun _ _ h => h,.start,.cold⟩

theorem Progress.lift (p : Progress source a dir batch initial first es rest rs prev table ids t)
    (keep : a.Keeps b) : Progress source b dir batch initial first es rest rs prev table ids t :=
  ⟨p.grew.trans keep,p.fields.lift keep,p.cache.lift keep⟩

theorem Progress.hit (p : Progress source a dir batch initial first es (e::rest) rs prev table ids t)
    (grow : a.Keeps b) (row : StepFields b (initial.length + rs.length) prev e r)
    (hit : table r.next = some (Log.target r)) :
    Progress source b dir batch initial first es rest (r::rs) e.stamp table ids t :=
  let q := p.lift grow
  ⟨q.grew,.step q.fields row,.hit r q.cache hit⟩

theorem Progress.read (p : Progress source a dir batch initial first es (e::rest) rs prev table ids t)
    (grow : a.Keeps b) (stamp : b.Keeps c) (row : StepFields c (initial.length + rs.length) prev e r)
    {id} (key : e.next = utf8 id) (cold : table r.next = none)
    (got : Access.Targeted b dir batch id u (.ok (Log.target r))) :
    Progress source c dir batch initial first es rest (r::rs) e.stamp (put table r)
      (ids ++ [r.next]) (t ++ u) :=
  let q := p.lift (grow.trans stamp)
  ⟨q.grew,.step q.fields row,
    .read r id q.cache cold (key ▸ row.next) (Access.retarget stamp got)⟩

theorem Progress.failed (p : Progress source a dir batch initial first es (e::rest) rs prev table ids t)
    (grow : a.Keeps b) {id key error} (named : b.lookup e.next = some key)
    (idEq : e.next = utf8 id) (absent : key ∉ rs.map Entry.next)
    (got : Access.Targeted b dir batch id u (.error error)) :
    Probe.Walk dir (t ++ u) ∧
    Progress source b dir batch initial first es (e::rest) rs prev table ids t ∧
    b.lookup (utf8 id) = some key ∧ table key = none ∧
    Access.Targeted b dir batch id u (.error error) := by
  have cold := cached_ids p.cache key
  refine ⟨(cache_source p.cache).1.join got.walk,p.lift grow,idEq ▸ named,?_,got⟩
  cases h : table key with
  | none => rfl
  | some v => exact False.elim (absent (cold.2.mp (cold.1.mpr (by simp [h]))))

def Verdict (a : Dictionary) (footer : Bytes) (rows : List Entry) (ids : List Nat) (result : Bool) :=
  ∃ n, a.lookup footer = some n ∧ Log.recover (rows.length,n) rows ids = result

theorem Progress.finish (p : Progress source a dir batch initial first es [] rs prev table ids t)
    (grow : a.Keeps b) {n result} (named : b.lookup footer = some n)
    (check : Log.recover ((initial ++ rs.reverse).length,n) (rs ++ initial.reverse) ids = result) :
    Probe.Walk dir t ∧ Progress source b dir batch initial first es [] rs prev table ids t ∧
    prev = finalStamp first es ∧ (rs ++ initial.reverse).length = initial.length + es.length ∧
    Verdict b footer (rs ++ initial.reverse) ids result := by
  obtain ⟨tagged,size⟩ := p.fields.progress
  refine ⟨(cache_source p.cache).1,p.lift grow,tagged,?_,n,named,?_⟩
  · simp only [List.length_append,List.length_reverse,List.length_nil] at *
    omega
  · simpa only [List.length_append,List.length_reverse,Nat.add_comm] using check

-- Instantiate the generalized loop at each of the three exits of openView.
theorem stopped {rows error} (failure : Miss dir rows t error) :
    ∃ a : Dictionary, ∃ e rest rs prev table ids x y key id,
      t = x ++ y ∧ Probe.Walk dir t ∧
      Progress a a dir [] [] [] (written rows).reverse (e::rest) rs prev table ids x ∧
      a.lookup (utf8 id) = some key ∧ table key = none ∧
      Access.Targeted a dir [] id y (.error error) := by
  obtain ⟨a,rs,table,ids,x,y,e,rest,prev,key,_,fields,cache,rfl,name,absent,⟨id,eq,got⟩,_⟩ := failure
  have p : Progress a a dir [] [] [] _ _ _ _ _ _ _ :=
    ⟨fun _ _ h => h,by simpa using blank fields,cache⟩
  exact ⟨a,e,rest,rs,prev,table,ids,x,y,key,id,rfl,p.failed p.grew name eq absent got⟩

theorem Bad.denied (h : Bad rs) : audit rs = false := by
  obtain ⟨later,r,prior,rfl,good,refused⟩ := h
  induction later with
  | nil => simpa [audit,good,Log.decision_eq] using refused
  | cons _ _ ih => simp [audit,ih]

theorem denied {rows} (failure : Rejected dir rows t) (footer) :
    ∃ a b : Dictionary, ∃ rs prev table ids, Probe.Walk dir t ∧
      Progress a b dir [] [] [] (written rows).reverse [] rs prev table ids t ∧
      Verdict b footer rs ids false := by
  obtain ⟨a,rs,table,ids,_,fields,cache,bad⟩ := failure
  have p : Progress a a dir [] [] [] _ _ _ _ _ _ _ :=
    ⟨fun _ _ h => h,by simpa using blank fields,cache⟩
  obtain ⟨named,grow,_⟩ := a.interned footer
  have no : Log.recover (([] ++ rs.reverse).length,(a.intern footer).1)
      (rs ++ [].reverse) ids = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have auditOk := (Log.checked.mp ok).1
    simp [bad.denied] at auditOk
  obtain ⟨walk,done,_,_,reject⟩ := p.finish grow named no
  exact ⟨_,_,_,_,_,_,walk,done,by simpa using reject⟩

theorem accepted (seen : Replayed source a es footer rs prev ids)
    (cache : Cached a dir batch rs table ids t) :
    Probe.Walk dir t ∧ Progress source a dir batch [] [] es [] rs prev table ids t ∧
    prev = finalStamp [] es ∧ rs.length = es.length ∧ Verdict a footer rs ids true := by
  have p : Progress source a dir batch [] [] es [] rs prev table ids t :=
    ⟨seen.grew,by simpa using blank seen.fields,cache⟩
  obtain ⟨n,named,ok⟩ := seen.checked
  have good : Log.recover (([] ++ rs.reverse).length,n) (rs ++ [].reverse) ids = true := by
    simpa using ok
  simpa using p.finish (fun _ _ h => h) named good

end Tig.Numbered.WireCache
