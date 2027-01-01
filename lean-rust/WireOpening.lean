import Attached
import Failure

namespace Tig.Numbered.WireCache
open Correspondence WireIndex WireFrame

-- Number any decoded prefix independently of whether it will pass
-- audit. Include the next requested name even if that read fails.
theorem dictionary {bs : List BoundRow} (valid : ∀ b ∈ bs, b.1.valid = true) (key : String) :
    ∃ a : Dictionary, a.Seeded ∧ a.Covers bs ∧ ∃ n, a.lookup (utf8 key) = some n := by
  let d := Dictionary.initial
  let keys := utf8 key :: (Dictionary.symbols bs).map utf8
  obtain ⟨keep,assigned⟩ := d.extended keys
  have seed := Dictionary.initial_seeded.grow keep
  refine ⟨_,seed,?_,assigned _ (.head _)⟩
  suffices "" ∉ Dictionary.symbols bs from fun s mem =>
    Dictionary.named seed s (by rintro rfl; contradiction)
      (assigned _ (.tail _ (List.mem_map.mpr ⟨_,mem,rfl⟩)))
  clear assigned seed keep keys
  have optional (s : String) : "" ∉ (if s.isEmpty then none else some s).toList := by
    split
    · simp
    · next ne => simp; rintro rfl; contradiction
  induction bs with
  | nil => simp [Dictionary.symbols]
  | cons b bs ih =>
    have h := valid b (.head _)
    have name : "" ≠ b.1.name := by
      intro eq; simp [Row.valid,validRef,← eq,show "".isEmpty = true from rfl] at h
    have target : "" ≠ b.1.next := by intro eq; simp [Row.valid,hexWord,← eq] at h
    have stamp (p) : "" ≠ b.1.seal p := by
      intro eq
      have n : (b.1.seal p).length = 64 := address_length _
      rw [← eq] at n
      contradiction
    simp [Dictionary.symbols,bindEvent,Row.attach,name,target,stamp,optional,
      ih (fun x mem => valid x (.tail _ mem))]

def Bad (rs : List Entry) :=
  ∃ later r prior, rs = later ++ r :: prior ∧ audit prior = true ∧
    Log.evaluate (cursor prior) r (Log.observe r prior) 0 ≠ 1

theorem bad {rs} (no : audit rs = false) : Bad rs := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    by_cases ok : audit rs = true
    · refine ⟨[],r,rs,rfl,ok,?_⟩
      simpa [audit,ok,Log.decision_eq] using no
    · obtain ⟨later,x,prior,eq,valid,reject⟩ := ih (Bool.eq_false_iff.mpr ok)
      exact ⟨r::later,x,prior,congrArg (List.cons r) eq,valid,reject⟩

def Miss (dir : UInt32) (rows : List Row) (t : Trace) (e : String) :=
  ∃ a : Dictionary, ∃ rs table ids before last r rest stamp key,
    a.Seeded ∧ RowFields a (written rows).reverse (r::rest) rs.reverse stamp ∧
    Cached a dir [] rs table ids before ∧ t = before ++ last ∧
    a.lookup r.next = some key ∧ key ∉ rs.map Entry.next ∧
    (∃ id, r.next = utf8 id ∧ Access.Targeted a dir [] id last (.error e)) ∧
    Listed r.next (written rows).reverse ∧
    ∀ f, Continuity.Closed f rows → Probe.Available dir f last → False

def Rejected (dir : UInt32) (rows : List Row) (t : Trace) :=
  ∃ a : Dictionary, ∃ rs table ids, a.Seeded ∧
    RowFields a (written rows).reverse [] rs.reverse (utf8 (lastSeal "" rows)) ∧
    Cached a dir [] rs table ids t ∧ Bad rs

theorem suffix (initial : List Row) (r : Row) (rest : List Row) :
    ∃ tail, (written (initial ++ r::rest)).reverse = (written initial).reverse ++
      event r (lastSeal "" initial) :: tail := by
  have extra (xs ys) : ∃ tail, sequence (xs ++ ys) = tail ++ sequence ys := by
    induction xs with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
      obtain ⟨tail,eq⟩ := ih
      rw [List.cons_append,sequence,eq]
      exact ⟨_::tail,rfl⟩
  obtain ⟨tail,eq⟩ := extra rest.reverse (r::initial.reverse)
  exact ⟨tail.reverse,by simp [written,eq,sequence]⟩

variable {dir : UInt32} {t : Trace} {data : Bytes} {rows : List Row} {e : String}

theorem miss (read : readLog data = .ok rows) (stop : Stops dir rows t e) : Miss dir rows t e := by
  obtain ⟨bs,idx,r,rest,before,last,rfl,rfl,seen,absent,failed⟩ := stop
  have valid := decoded_rows read
  have early : ∀ b ∈ bs, b.1.valid = true :=
    fun b h => valid _ (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)))
  obtain ⟨a,seed,all,key,named⟩ := dictionary early r.next
  obtain ⟨table,ids,cache,same⟩ := numbered seed seen all
  have target : hexWord 64 r.next = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (valid _ (List.mem_append_right _ (.head _)))).1).2
  have neq : r.next ≠ "" := by intro eq; simp [hexWord,eq] at target
  have num : a.lookup (utf8 r.next) = some ((a.index seed).id r.next) :=
    (Dictionary.named seed r.next neq ⟨key,named⟩).assigned.1
  obtain ⟨tail,eq⟩ := suffix (bs.map Prod.fst).reverse r rest
  refine ⟨a,_,table,ids,before,last,event r (lastSeal "" (bs.map Prod.fst).reverse),tail,
    prior (sequence (bs.map Prod.fst)),_,seed,?_,cache,rfl,num,?_,⟨r.next,rfl,.failed failed⟩,?_,?_⟩
  · rw [eq,written,List.reverse_reverse]
    exact ordered (Correspondence.actual seed all) _
  · intro mem
    have hit := ((cached_ids cache _).1.mp ((cached_ids cache _).2.mpr mem))
    rw [same,absent] at hit
    contradiction
  · rw [eq]
    exact List.mem_map.mpr ⟨_,List.mem_append_right _ (.head _),rfl⟩
  · intro f closed reads
    exact Probe.readable_root failed reads (closed _ (List.mem_append_right _ (.head _)))

theorem rejected {bound} (read : readLog data = .ok rows)
    (run : Script.Runs ((attachRows [] rows).run dir) t (.ok bound))
    (no : replay (events bound) ≠ true) : Rejected dir rows t := by
  obtain ⟨rfl,idx,seen⟩ := attach run
  have valid : ∀ b ∈ bound.reverse, b.1.valid = true :=
    fun b h => decoded_rows read _ (List.mem_map.mpr ⟨_,List.mem_reverse.mp h,rfl⟩)
  obtain ⟨a,seed,all,_⟩ := dictionary valid ""
  obtain ⟨table,ids,cache,_⟩ := numbered seed seen all
  refine ⟨_,_,_,_,seed,?_,cache,bad (by rw [audit_exact]; exact Bool.eq_false_iff.mpr no)⟩
  have forward := consumed (Correspondence.actual seed all)
  rw [Correspondence.last,List.map_reverse,List.reverse_reverse] at forward
  exact forward

inductive Problem (dir : UInt32) : Trace → String → Prop where
  | io {t} : Script.Runs ((Probe.get "journal").run dir) t (.error "missing journal") →
      Problem dir t "missing journal"
  | missing {t} : Script.Runs ((Probe.get "journal").run dir) t (.ok none) →
      Problem dir t "missing journal"
  | malformed {t data e} : Script.Runs ((Probe.get "journal").run dir) t (.ok (some data)) →
      readLog data = .error e → Problem dir t e
  | decoded {t u data rows e} :
      Script.Runs ((Probe.get "journal").run dir) t (.ok (some data)) →
      readLog data = .ok rows → Probe.Walk dir u →
      (Miss dir rows u e ∨ (e = "journal rejected" ∧ Rejected dir rows u)) →
      Problem dir (t ++ u) e

private theorem missing (h : Script.Runs ((Probe.get "journal").run dir) t (.error e)) :
    e = "missing journal" := by
  simp only [Probe.get,Probe.run,Bind.bind,Script.thenDo,Script.call,Pure.pure] at h
  cases h with
  | ask h =>
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h; rfl
      · cases h with
        | ask h => cases h with
          | ask h => dsimp only at h; split at h <;> cases h; rfl

structure Unloaded (dir : UInt32) (t : Trace) (e : String) : Prop where
  run : Script.Runs (openView.run dir) t (.error e)
  problem : Problem dir t e

theorem load_failure (run : Script.Runs (openView.run dir) t (.error e)) : Unloaded dir t e := by
  refine ⟨run,?_⟩
  unfold openView at run
  rcases Probe.split_any run with ⟨msg,eq,fail⟩ | ⟨raw,left,right,rfl,get,rest⟩
  · cases eq
    have same := missing fail
    subst e
    exact .io fail
  cases raw with
  | none => cases rest; rw [List.append_nil]; exact .missing get
  | some bytes =>
    dsimp only at rest
    cases read : readLog bytes with
    | error err =>
      rw [read] at rest
      cases rest
      rw [List.append_nil]
      exact .malformed get read
    | ok rows =>
      rw [read] at rest
      change Script.Runs ((attachRows [] rows >>= fun bound =>
        if ok : replay (events bound) = true then pure (⟨bound,ok,.make _⟩ : View)
        else Probe.fail "journal rejected").run dir) right (.error e) at rest
      rcases Probe.split_any rest with ⟨err,eq,fail⟩ | ⟨bound,x,y,rfl,good,done⟩
      · cases eq
        exact .decoded get read (Probe.walk fail) (.inl (miss read (attach fail)))
      · split at done
        · cases done
        · next no =>
          cases done
          rw [List.append_nil]
          exact .decoded get read (Probe.walk good) (.inr ⟨rfl,rejected read good no⟩)

theorem cannot_refuse {f j} (valid : Recoverable f j)
    (file : f "journal" = some (journalBytes j)) (reads : Probe.Reads dir f t)
    (failed : Unloaded dir t e) : False := by
  obtain ⟨v,_,disk,_⟩ := valid.restart (Extends.refl f) file
  have observed := Probe.reads_refine _ (names_consistent f) failed.run reads
  rw [open_iff.mpr disk] at observed
  contradiction

def Loaded (dir : UInt32) (t : Trace) (v : View) :=
  ∃ left right bytes, t = left ++ right ∧
    Script.Runs ((Probe.get "journal").run dir) left (.ok (some bytes)) ∧
    readLog bytes = .ok (v.rows.map Prod.fst) ∧ Probe.Walk dir right ∧
    Script.Runs ((attachRows [] (v.rows.map Prod.fst)).run dir) right (.ok v.rows) ∧
    ∃ a : Dictionary, ∃ seed : a.Seeded, a.Covers v.rows.reverse ∧
      let rs := entries (a.index seed) v.rows.reverse
      let rows := v.rows.map Prod.fst
      let stamp := lastSeal "" rows
      OpenPrefix (magic ++ prefixRows "" rows) rows stamp a rs ∧
      ∃ table ids, Cached a dir [] rs table ids right ∧
        Replayed a a (written rows).reverse (utf8 stamp) rs (utf8 stamp) ids

theorem loaded {v} (run : Script.Runs (openView.run dir) t (.ok v)) : Loaded dir t v := by
  unfold openView at run
  obtain ⟨raw,left,right,rfl,get,rest⟩ := Probe.split_run run
  cases raw with
  | none => cases rest
  | some bytes =>
    dsimp only at rest
    cases read : readLog bytes <;> rw [read] at rest
    · cases rest
    next rows =>
      change Script.Runs ((attachRows [] rows >>= fun bound =>
        if ok : replay (events bound) = true then pure (⟨bound,ok,.make _⟩ : View)
        else Probe.fail "journal rejected").run dir) right (.ok v) at rest
      obtain ⟨bound,x,y,rfl,good,done⟩ := Probe.split_run rest
      split at done
      · next ok =>
        cases done
        obtain ⟨rfl,_⟩ := attach good
        have valid : ∀ b ∈ bound.reverse, b.1.valid = true :=
          fun b h => decoded_rows read _ (List.mem_map.mpr ⟨_,List.mem_reverse.mp h,rfl⟩)
        obtain ⟨a,seed,all,_⟩ := dictionary valid ""
        let view : View := ⟨bound,ok,.make _⟩
        obtain ⟨table,ids,cache,replayed,_⟩ := reconstructed (v := view) seed all read good
        exact ⟨left,x,bytes,by rw [List.append_nil],get,read,Probe.walk good,good,
          a,seed,all,WireFrame.actual (v := view) seed read all,table,ids,cache,replayed⟩
      · cases done

end Tig.Numbered.WireCache
