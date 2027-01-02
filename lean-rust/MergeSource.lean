import ExecutableBase
import MergeImages

namespace Tig.Numbered.MergeSource
open Correspondence WireIndex WireFrame WireCache Ancestry Probe

def PublishedAs (d : Dictionary) (es : List WireEvent) (rs : List Entry) (s : String) (i : Nat) :=
  d.lookup (utf8 s) = some i ∧ published i rs ≠ 0 ∧ Listed (utf8 s) es

def Selected (d : Dictionary) (es : List WireEvent) (rs : List Entry) (x y q : String) :=
  ∃ i j, let k := Ancestry.base i j rs
    k ≠ 0 ∧ PublishedAs d es rs x i ∧ PublishedAs d es rs y j ∧ PublishedAs d es rs q k ∧
    ∃ db, Log.Bound db rs ∧ Unique db i j k

variable {d b : Dictionary} {v : View} {x y q : String} {dir : UInt32}
  {es : List WireEvent} {rs : List Entry} {u t : Trace}

theorem published_as (seed : d.Seeded) (covered : d.Covers v.rows.reverse)
    (fields : Correspondence.Aligned d es.reverse (numbered (d.index seed) v))
    (seenID : published (d.code q) (numbered (d.index seed) v) ≠ 0) :
    PublishedAs d es (numbered (d.index seed) v) q (d.code q) := by
  have seen := (visible (d.index seed) v q).mp seenID
  obtain ⟨i,key,pub⟩ := Continuity.locate (rest := []) seed covered (by simpa using seen) rfl
  have known : d.Named q := by
    cases i with
    | zero => exact False.elim ((Log.found.mp pub).1 rfl)
    | succ i => exact ⟨i,key⟩
  have named := known.assigned.1
  refine ⟨named,seenID,?_⟩
  simpa using (occurs fields (utf8 q)).mpr
    ⟨_,named,List.mem_map.mpr (Log.found.mp seenID).2⟩

-- IDs may be interned after opening. Only tokens already in the
-- replayed journal can participate in a successful selection.
theorem unchanged (seed : d.Seeded) (covered : d.Covers v.rows.reverse)
    (fields : Correspondence.Aligned d es.reverse (numbered (d.index seed) v))
    {i j} (grow : d.Keeps b) (lhs : b.lookup (utf8 x) = some i) (rhs : b.lookup (utf8 y) = some j) :
    Ancestry.base i j (numbered (d.index seed) v) =
      Ancestry.base (d.code x) (d.code y) (numbered (d.index seed) v) := by
  let rows := numbered (d.index seed) v
  have ok := audited (d.index seed) v
  have original {s k} (hit : b.lookup (utf8 s) = some k) (pub : published k rows ≠ 0) :
      k = d.code s := by
    obtain ⟨spelling,rfl⟩ := Ancestry.named pub
    have old := (published_as (q := spelling) seed covered fields pub).1
    have same := utf8_injective (Dictionary.unique_token hit (grow _ _ old))
    rw [same]
    rfl
  have current {s k} (hit : b.lookup (utf8 s) = some k) (pub : published (d.code s) rows ≠ 0) :
      k = d.code s := Option.some.inj (hit.symm.trans (grow _ _ (published_as seed covered fields pub).1))
  by_cases nz : Ancestry.base i j rows ≠ 0
  · obtain ⟨l,r,_⟩ := operands ok nz
    rw [original lhs l,original rhs r]
  by_cases yes : Ancestry.base (d.code x) (d.code y) rows ≠ 0
  · obtain ⟨l,r,_⟩ := operands ok yes
    rw [current lhs l,current rhs r]
  exact (Classical.byContradiction nz).trans (Classical.byContradiction yes).symm

theorem selected (seed : d.Seeded) (covered : d.Covers v.rows.reverse)
    (fields : Correspondence.Aligned d es.reverse (numbered (d.index seed) v))
    {db} (bound : Log.Bound db (numbered (d.index seed) v))
    (hit : Tig.base v.log x y = .ok q) :
    Selected d es (numbered (d.index seed) v) x y q := by
  let a := d.index seed
  have chosen := (succeeds bound x y q).mpr hit
  have nz : Ancestry.base (a.id x) (a.id y) (numbered a v) ≠ 0 := by
    rw [chosen]
    exact a.positive _
  obtain ⟨l,r,result⟩ := operands (audited a v) nz
  refine ⟨a.id x,a.id y,nz,published_as seed covered fields l,published_as seed covered fields r,
    ?_,db,bound,(exact_base bound (audited a v) l r nz).mp rfl⟩
  rw [chosen] at result ⊢
  exact published_as seed covered fields result

def Inputs (d : Dictionary) (es : List WireEvent) (rs : List Entry) (dir : UInt32)
    (v : View) (x y : String) (t : Trace) (changes : Changes) :=
  ∃ q old left right first second third,
    Selected d es rs x y q ∧ t = first ++ (second ++ third) ∧
    Listing.Manifest dir v q first old ∧ Listing.Manifest dir v x second left ∧
    Listing.Manifest dir v y third right ∧ plan old left right = .ok changes ∧
    Choices.Resolved old left right changes

def BeforeEdit (d : Dictionary) (es : List WireEvent) (rs : List Entry) (dir : UInt32)
    (v : View) (x y : String) (t : Trace) (error : String) :=
  (∃ i j b, d.Keeps b ∧ b.lookup (utf8 x) = some i ∧ b.lookup (utf8 y) = some j ∧
    Ancestry.base i j rs = 0 ∧ t = [] ∧ error = "conflict") ∨
  ∃ q, Selected d es rs x y q ∧
    ((Listing.FailedInputs dir v q x y t error ∧ TraceFailure.Normal error) ∨
      ∃ old left right first second third, t = first ++ (second ++ third) ∧
        Listing.Manifest dir v q first old ∧ Listing.Manifest dir v x second left ∧
        Listing.Manifest dir v y third right ∧ plan old left right = .error error ∧
        error = "conflict" ∧ Choices.ConflictAt old left right)

theorem plan_inputs {source footer stamp ids table name guard out}
    (seed : d.Seeded) (covered : d.Covers v.rows.reverse)
    (replayed : Replayed source d es footer (numbered (d.index seed) v) stamp ids)
    (cache : Cached d dir [] (numbered (d.index seed) v) table ids u)
    (run : Script.Runs ((v.mergeInto name x y guard).run dir) t out)
    (current : Precheck v name x = none) (valid : guard.any (fun key => !hexWord 64 key) = false) :
    (∃ error, out = .error error ∧ BeforeEdit d es (numbered (d.index seed) v) dir v x y t error) ∨
    ∃ changes input rest, t = input ++ rest ∧ Walk dir input ∧
      Inputs d es (numbered (d.index seed) v) dir v x y input changes ∧
      EditTrace dir v name x y guard [] changes rest out := by
  have fields := Correspondence.complete replayed.fields
  rw [List.reverse_reverse] at fields
  have bound := cache_bound cache (fun i => (table i).getD (0,0,0,0)) (fun _ _ h => by simp [h])
  cases choice : Tig.base v.log x y with
  | error msg =>
    have zero := same_base bound x y
    rw [choice] at zero
    have bad : Tig.base v.log x y = .error "conflict" := Ancestry.conflict bound zero
    have trace := merge_trace run
    simp only [MergeTrace,current,valid,Bool.false_eq_true,if_false,bad] at trace
    obtain ⟨lhs,first,_⟩ := d.interned (utf8 x)
    obtain ⟨rhs,last,_⟩ := (d.intern (utf8 x)).2.interned (utf8 y)
    have grow := first.trans last
    have agree := unchanged seed covered fields grow (last _ _ lhs) rhs
    exact .inl ⟨_,trace.2,.inl ⟨_,_,_,grow,last _ _ lhs,rhs,agree.trans zero,trace.1,rfl⟩⟩
  | ok q =>
    have chosen := selected seed covered fields bound choice
    rcases Listing.merge_inputs run current valid choice with
      ⟨e,failed,stop,normal⟩ | ⟨old,left,right,l,m,r,rest,rfl,first,second,third,after⟩
    · exact .inl ⟨e,failed,.inr ⟨q,chosen,.inl ⟨stop,normal⟩⟩⟩
    cases h : plan old left right <;> rw [h] at after
    · next msg =>
      have same : msg = "conflict" := by simp only [plan] at h; split at h <;> cases h; rfl
      subst msg
      obtain ⟨rfl,failed⟩ := after
      exact .inl ⟨_,failed,.inr ⟨q,chosen,.inr ⟨old,left,right,l,m,r,by simp,
        first,second,third,h,rfl,(Choices.plan_conflict ..).mp h⟩⟩⟩
    · next changes =>
      exact .inr ⟨changes,_,rest,by simp [List.append_assoc],Listing.walks first second third,
        ⟨q,old,left,right,l,m,r,chosen,rfl,first,second,third,h,Choices.resolved h⟩,after⟩

theorem preflight {name guard out}
    (run : Script.Runs ((v.mergeInto name x y guard).run dir) t out) :
    Walk dir t ∧
    match Precheck v name x with
    | some e => t = [] ∧ out = .error e
    | none => if guard.any (fun key => !hexWord 64 key) then
        t = [] ∧ out = .error "invalid required ID"
      else True := by
  refine ⟨Probe.walk run,?_⟩
  have observed := merge_trace run
  unfold MergeTrace at observed
  cases check : Precheck v name x <;> rw [check] at observed
  · cases h : guard.any (fun key => !hexWord 64 key) <;> simp only [h] at observed ⊢
    · trivial
    · exact observed
  · exact observed

theorem opened_inputs {name guard out}
    (read : Script.Runs (openView.run dir) u (.ok v))
    (run : Script.Runs ((v.mergeInto name x y guard).run dir) t out)
    (current : Precheck v name x = none) (valid : guard.any (fun key => !hexWord 64 key) = false) :
    ∃ (d : Dictionary) (seed : d.Seeded), ∃ pre after table ids,
      u = pre ++ after ∧ d.Covers v.rows.reverse ∧
      let rs := Ancestry.numbered (d.index seed) v
      let es := (written (v.rows.map Prod.fst)).reverse
      Cached d dir [] rs table ids after ∧
      ((∃ error, out = .error error ∧ BeforeEdit d es rs dir v x y t error) ∨
       ∃ changes input rest, t = input ++ rest ∧ Walk dir input ∧ Inputs d es rs dir v x y input changes ∧
         EditTrace dir v name x y guard [] changes rest out) := by
  obtain ⟨pre,after,_,eq,_,_,_,_,d,seed,all,_,table,ids,cache,replayed⟩ := loaded read
  exact ⟨d,seed,pre,after,table,ids,eq,all,cache,plan_inputs seed all replayed cache run current valid⟩

end Tig.Numbered.MergeSource
