import WireCache
import Scan

namespace Tig.Numbered.WireCache
open Correspondence WireIndex WireFrame

-- Match the executable cache, including its redundant front entry on
-- hits. The bound rows use the same newest-first order as entries.
inductive Visited (dir : UInt32) : List BoundRow → Tig.Index → Trace → Prop where
  | start : Visited dir [] [] []
  | hit {bs idx t s} (r : Row) : Visited dir bs idx t → idx.lookup r.next = some s →
      Visited dir ((r,s)::bs) ((r.next,s)::idx) t
  | read {bs idx t u s} (r : Row) : Visited dir bs idx t → idx.lookup r.next = none →
      Probe.Decoded dir [] r.next readSnapshot u (.ok s) →
      Visited dir ((r,s)::bs) ((r.next,s)::idx) (t ++ u)

variable {a : Dictionary} {dir : UInt32} {bs : List BoundRow} {idx : Tig.Index}
  {t before : Trace} {rows : List Row}

def Stops (dir : UInt32) (rows : List Row) (t : Trace) (e : String) :=
  ∃ bs idx r rest prior last,
    rows = (bs.map Prod.fst).reverse ++ (r::rest) ∧ t = prior ++ last ∧
    Visited dir bs idx prior ∧ idx.lookup r.next = none ∧
    Probe.Decoded dir [] r.next readSnapshot last (.error e)

def Attached (dir : UInt32) (rows : List Row) (t : Trace) : Result (List BoundRow) → Prop
  | .ok bound => rows = bound.map Prod.fst ∧ ∃ idx, Visited dir bound.reverse idx t
  | .error e => Stops dir rows t e

theorem traverse {out} (prior : Visited dir bs idx before)
    (run : Script.Runs ((attachRows idx rows).run dir) t out) :
    Attached dir ((bs.map Prod.fst).reverse ++ rows) (before ++ t)
      (out.map (fun more => bs.reverse ++ more)) := by
  induction rows generalizing out bs idx before t with
  | nil =>
    cases run
    simp [Except.map,Attached]
    exact ⟨_,prior⟩
  | cons r rs ih =>
    rw [attachRows] at run
    let k (s : Snapshot) := do return (r,s) :: (← attachRows ((r.next,s)::idx) rs)
    have advance (s : Snapshot) (x y : Trace) (eq : t = x ++ y)
        (step : Visited dir ((r,s)::bs) ((r.next,s)::idx) (before ++ x))
        (tail : Script.Runs ((k s).run dir) y out) :
        Attached dir ((bs.map Prod.fst).reverse ++ r::rs) (before ++ t)
          (out.map (fun more => bs.reverse ++ more)) := by
      subst t
      unfold k at tail
      rcases Probe.split_any tail with ⟨e,rfl,bad⟩ | ⟨more,left,right,rfl,ok,done⟩
      · simpa [Except.map,List.append_assoc] using ih step bad
      · cases done
        simpa [Except.map,List.append_assoc] using ih step ok
    cases h : idx.lookup r.next with
    | some found =>
      rw [h] at run
      exact advance found [] t rfl (by rw [List.append_nil]; exact .hit r prior h) run
    | none =>
      rw [h] at run
      rcases Probe.split_any run with ⟨e,rfl,bad⟩ | ⟨s,x,y,eq,got,tail⟩
      · exact ⟨bs,idx,r,rs,before,t,rfl,rfl,prior,h,Probe.decoded bad⟩
      · exact advance s x y eq (.read r prior h (Probe.decoded got)) tail

theorem attach {out} (run : Script.Runs ((attachRows [] rows).run dir) t out) :
    Attached dir rows t out := by
  have h := traverse .start run
  cases out <;> simpa [Except.map] using h

def info (i : Index) (s : Snapshot) : Log.Target :=
  (3,token i (if s.first.isEmpty then none else some s.first),
     token i (if s.second.isEmpty then none else some s.second),s.tree.length)

def Matches (i : Index) (idx : Tig.Index) (table : Table) :=
  ∀ key, table (i.id key) = (idx.lookup key).map (info i)

theorem numbered (seed : a.Seeded) (seen : Visited dir bs idx t) (all : a.Covers bs) :
    let i := a.index seed
    ∃ table ids, Cached a dir [] (entries i bs) table ids t ∧ Matches i idx table := by
  dsimp only
  let i := a.index seed
  induction seen with
  | start => exact ⟨_,_,.cold,fun _ => rfl⟩
  | @hit bs idx t s r _ found ih =>
    obtain ⟨table,ids,cache,same⟩ := ih (fun q h => all q (by simp [Dictionary.symbols,h]))
    rw [entries]
    refine ⟨table,ids,.hit _ cache ?_,?_⟩
    · change table (i.id r.next) = some (info i s)
      rw [same,found]; rfl
    · intro q
      rw [same]
      by_cases eq : q = r.next
      · simp [eq,found]
      · simp [List.lookup,beq_eq_false_iff_ne.mpr eq]
  | @read bs idx t u s r _ miss read ih =>
    obtain ⟨table,ids,cache,same⟩ := ih (fun q h => all q (by simp [Dictionary.symbols,h]))
    rw [entries]
    refine ⟨_,_,.read _ r.next cache ?_ ?_ ?_,?_⟩
    · change table (i.id r.next) = none
      rw [same,miss]; rfl
    · exact (all r.next (by simp [Dictionary.symbols,bindEvent,Row.attach])).assigned.1
    · exact .read read
        (Dictionary.optional seed _ (fun q h => all q (by
          simp [Dictionary.symbols,bindEvent,Row.attach,h])))
        (Dictionary.optional seed _ (fun q h => all q (by
          simp [Dictionary.symbols,bindEvent,Row.attach,h])))
    · intro q
      change (if i.id q = i.id r.next then some (info i s) else table (i.id q)) =
        (((r.next,s)::idx).lookup q).map (info i)
      by_cases eq : q = r.next
      · simp [eq]
      · rw [if_neg (mt i.unique.eq_iff.mp eq),same]
        simp [List.lookup,beq_eq_false_iff_ne.mpr eq,i]

-- Supply the actual miss IDs to the footer check, in place of
-- the all-target witness that suffices for a fresh append.
theorem reconstructed {v : View} {data} (seed : a.Seeded) (all : a.Covers v.rows.reverse)
    (read : readLog data = .ok rows)
    (run : Script.Runs ((attachRows [] rows).run dir) t (.ok v.rows)) :
    let rs := entries (a.index seed) v.rows.reverse
    let events := (written rows).reverse
    let stamp := utf8 (lastSeal "" rows)
    ∃ table ids, Cached a dir [] rs table ids t ∧ Replayed a a events stamp rs stamp ids ∧
      ids.Nodup ∧ ∀ q, a.lookup ((WireMaps.refs events)[q]?.getD []) = numeric rs (a.lookup q) := by
  obtain ⟨rfl,idx,seen⟩ := attach run
  let rs := entries (a.index seed) v.rows.reverse
  obtain ⟨table,ids,cache,_⟩ := numbered seed seen all
  have opened := WireFrame.actual seed read all
  have ne : rs ≠ [] := by
    intro blank
    have length := WireCheck.length opened.aligned
    change _ = rs.length at length
    rw [blank] at length
    have count (xs) : (sequence xs).length = xs.length := by
      induction xs <;> simp [sequence, *]
    exact (LogCodec.anchored read).1 (List.length_eq_zero_iff.mp
      (by simpa [written,count] using length))
  have full := replayed opened (fun _ _ h => h) ne
  obtain ⟨n,key,accepted⟩ := full.checked
  obtain ⟨ok,covered,cursor,nonzero⟩ := Log.checked.mp accepted
  have complete : Log.covered rs ids = true := List.all_eq_true.mpr (fun q mem =>
    List.all_eq_true.mp covered q ((cached_ids cache q).2.mp mem))
  have loaded : Replayed a a (written (v.rows.map Prod.fst)).reverse
      (utf8 (lastSeal "" (v.rows.map Prod.fst))) rs (utf8 (lastSeal "" (v.rows.map Prod.fst))) ids :=
    ⟨full.grew,full.fields,n,key,Log.checked.mpr ⟨ok,complete,cursor,nonzero⟩⟩
  exact ⟨_,_,cache,loaded,unique_ids cache,map_replay seed loaded cache⟩

-- Physical audit and replay have separate traces. Both refer to the
-- exact set of byte IDs in the opened journal.
theorem published {v : View} {refs} (run : Script.Runs (v.audit.run dir) t (.ok refs))
    {q} (present : Listed q (written (v.rows.map Prod.fst)).reverse) :
    ∃ id, utf8 id = q ∧ Scan.Root dir t id := by
  have targets (xs) :
      (sequence xs).map WireEvent.next = xs.map (fun x => utf8 x.next) := by
    induction xs <;> simp [sequence,event, *]
  simp only [Listed,written,List.map_reverse,List.mem_reverse,targets,List.map_map] at present
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp present
  exact ⟨_,rfl,(Scan.audit run).2.1 (bindEvent b)
    (List.mem_map.mpr ⟨b,List.mem_reverse.mpr mem,rfl⟩)⟩

theorem stored_parents {v : View} {data f} (seed : a.Seeded) (all : a.Covers v.rows.reverse)
    (read : readLog data = .ok rows)
    (run : Script.Runs ((attachRows [] rows).run dir) t (.ok v.rows))
    (stable : Probe.Stable dir f t) {q} (present : Listed q (written rows).reverse) :
    ∃ id, utf8 id = q ∧ Continuity.Family f v.log id := by
  obtain ⟨table,ids,cache,loaded,_⟩ := reconstructed seed all read run
  have observed := backed cache stable
  have aligned : Correspondence.Aligned a (written rows) (entries (a.index seed) v.rows.reverse) :=
    by simpa using complete loaded.fields
  obtain ⟨_,_,accepted⟩ := loaded.checked
  have audited := (Log.checked.mp accepted).1
  obtain ⟨i,key,pub⟩ := known_id aligned audited present
  obtain ⟨r,mem,eq⟩ := (Log.found.mp pub).2
  obtain ⟨id,_,named,_⟩ := observed r mem
  rw [eq] at named
  refine ⟨id,Dictionary.unique_token named key,
    Continuity.family seed observed audited ?_ named pub⟩
  intro name n token hit
  exact (Access.published_name seed all (fun _ _ h => h) token).mp hit

end Tig.Numbered.WireCache
