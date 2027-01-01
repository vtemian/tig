import Checked

namespace Tig.Probe

-- Distribute the actual host interpreter over a planner composition.
-- A failure keeps its trace and never enters the continuation.
def continueWith {α β} (dir : UInt32) (k : α → Probe β) : Result α → Script (Result β)
  | .error e => .done (.error e)
  | .ok a => (k a).run dir

theorem distribute {α β} (dir : UInt32) (p : Probe α) (k : α → Probe β) :
    (p >>= k).run dir = (p.run dir >>= continueWith dir k) := by
  induction p with
  | done | fail => rfl
  | read key next ih =>
    simp only [run,Bind.bind,thenDo,Script.thenDo,Script.call,Pure.pure]
    congr 1
    funext f
    split
    · exact ih _
    · split
      · rfl
      · congr 1
        funext r
        congr 1
        funext cl
        dsimp only
        split
        · rfl
        · exact ih _

theorem split_any {α β} {p : Probe α} {k : α → Probe β} {dir t out}
    (h : Script.Runs ((p >>= k).run dir) t out) :
    (∃ e, out = .error e ∧ Script.Runs (p.run dir) t (.error e)) ∨
    ∃ a left right, t = left ++ right ∧ Script.Runs (p.run dir) left (.ok a) ∧
      Script.Runs ((k a).run dir) right out := by
  rw [distribute] at h
  obtain ⟨result,l,r,rfl,head,tail⟩ := Script.bind_runs _ _ h
  cases result with
  | error e => cases tail; exact .inl ⟨e,rfl,by simpa using head⟩
  | ok a => exact .inr ⟨a,l,r,rfl,head,tail⟩

def Decoded {α} (dir : UInt32) (b : Batch) (id : String) (parse : Bytes → Result α)
    (t : Trace) (out : Result α) :=
  ∃ seen, Probed dir b id t seen ∧ out = ((seen >>= inspected id) >>= parse)

theorem decoded {α dir b id t out} {parse : Bytes → Result α}
    (h : Script.Runs ((loadObject b id >>= fun raw => lift (parse raw)).run dir) t out) :
    Decoded dir b id parse t out := by
  rcases split_any h with ⟨e,rfl,failed⟩ | ⟨raw,left,right,rfl,read,done⟩
  · obtain ⟨seen,got,same⟩ := read_object failed
    exact ⟨seen,got,by rw [← same]; rfl⟩
  · obtain ⟨seen,got,same⟩ := read_object read
    have eq : right = [] ∧ out = parse raw := by
      cases h : parse raw <;> rw [h] at done <;> cases done <;> exact ⟨rfl,rfl⟩
    rw [eq.1,List.append_nil]
    exact ⟨seen,got,by rw [← same]; exact eq.2⟩

theorem Decoded.success {α dir b id t a} {parse : Bytes → Result α}
    (h : Decoded dir b id parse t (.ok a)) :
    ∃ raw, Probed dir b id t (.ok (some raw)) ∧ address raw = id ∧ parse raw = .ok a := by
  obtain ⟨seen,got,same⟩ := h
  cases seen with
  | error => contradiction
  | ok prior =>
    cases prior with
    | none => contradiction
    | some raw =>
      change Except.ok a = (verified id raw >>= parse) at same
      unfold verified at same
      split at same
      · next hash => exact ⟨raw,got,hash,same.symm⟩
      · contradiction

theorem Decoded.failure {α dir b id t e} {parse : Bytes → Result α}
    (h : Decoded dir b id parse t (.error e)) :
    Probed dir b id t (.error e) ∨
    (Probed dir b id t (.ok none) ∧ e = "missing object") ∨
    ∃ raw, Probed dir b id t (.ok (some raw)) ∧
      ((address raw ≠ id ∧ e = "object digest mismatch") ∨
       (address raw = id ∧ parse raw = .error e)) := by
  obtain ⟨seen,got,same⟩ := h
  cases seen with
  | error => cases same; exact .inl got
  | ok prior =>
    cases prior with
    | none => cases same; exact .inr (.inl ⟨got,rfl⟩)
    | some raw =>
      refine .inr (.inr ⟨raw,got,?_⟩)
      change Except.error e = (verified id raw >>= parse) at same
      unfold verified at same
      split at same
      · next hash => exact .inr ⟨hash,same.symm⟩
      · next wrong => cases same; exact .inl ⟨wrong,rfl⟩

-- The final target probe uses exactly the proposed address, after
-- ref validation and before any result of the authorization check.
theorem target {dir v batch row g t p}
    (h : Script.Runs ((prepare v batch row g).run dir) t (.ok p)) :
    validRef row.name = true ∧ p.batch = batch ∧ p.row = row ∧ p.prior = v ∧ p.guardID = g ∧
    Probed dir batch row.next t (.ok (some (snapshot p.target))) ∧
    address (snapshot p.target) = row.next ∧ readSnapshot (snapshot p.target) = .ok p.target := by
  unfold prepare at h
  split at h
  · cases h
  · next valid =>
    obtain ⟨_,_,_,rfl,start,rest⟩ := split_run h
    cases start
    obtain ⟨s,_,_,rfl,read,done⟩ := split_run rest
    have d : Decoded dir batch row.next readSnapshot _ (.ok s) := decoded read
    obtain ⟨raw,got,hash,parse⟩ := d.success
    rw [(snapshot_inverse parse).1] at got hash parse
    split at done <;> cases done
    simpa using And.intro (by simpa using valid : validRef row.name = true)
      (And.intro got (And.intro hash parse))

def failureCode {α} : Result α → Option String
  | .error e => some e
  | .ok _ => none

-- Each step consumes the exact subtrace for one child. A failed
-- decoder consumes the last calls and leaves the suffix untouched.
inductive Children {α} (dir : UInt32) (batch : Batch) (parse : String → Bytes → Result α) :
    Entries → Trace → Option String → Prop where
  | nil : Children dir batch parse [] [] none
  | step {tag key xs left right body out} : Decoded dir batch key (parse tag) left (.ok body) →
      Children dir batch parse xs right out →
      Children dir batch parse ((tag,key)::xs) (left ++ right) out
  | failed {tag key xs t e} : Decoded dir batch key (parse tag) t (.error e) →
      Children dir batch parse ((tag,key)::xs) t (some e)

def blobs (_ : String) := strip "blob"
def buckets (tag : String) (raw : Bytes) := readBucket raw tag

theorem check_blobs {dir batch xs t out}
    (h : Script.Runs ((checkBlobs batch xs).run dir) t out) :
    Children dir batch blobs xs t (failureCode out) := by
  induction xs generalizing t with
  | nil => cases h; exact .nil
  | cons pair more ih =>
    rcases pair with ⟨path,id⟩
    rcases split_any h with ⟨e,rfl,bad⟩ | ⟨_,_,_,rfl,head,tail⟩
    · rcases split_any bad with ⟨_,eq,failed⟩ | ⟨_,_,_,_,_,done⟩
      · cases eq; exact .failed (decoded failed)
      · cases done
    · obtain ⟨_,_,_,rfl,read,done⟩ := split_run head
      cases done
      rw [List.append_nil]
      exact .step (decoded read) (ih tail)

theorem check_buckets {dir batch xs t out}
    (h : Script.Runs ((scanChildren xs batch).run dir) t out) :
    Children dir batch buckets xs t (failureCode out) := by
  induction xs generalizing t with
  | nil => cases h; exact .nil
  | cons pair more ih =>
    rcases pair with ⟨tag,id⟩
    rw [scanChildren,List.forIn_cons] at h
    rcases split_any h with ⟨e,rfl,bad⟩ | ⟨_,_,_,rfl,head,tail⟩
    · rcases split_any bad with ⟨_,eq,failed⟩ | ⟨_,_,_,_,_,done⟩
      · cases eq; exact .failed (decoded failed)
      · cases done
    · obtain ⟨_,_,_,rfl,read,done⟩ := split_run head
      cases done
      rw [List.append_nil]
      exact .step (decoded read) (ih tail)

theorem Children.first_failure {α dir batch xs t e} {parse : String → Bytes → Result α}
    (h : Children dir batch parse xs t (some e)) :
    ∃ before tag key rest earlier last, xs = before ++ (tag,key)::rest ∧ t = earlier ++ last ∧
      Children dir batch parse before earlier none ∧ Decoded dir batch key (parse tag) last (.error e) := by
  generalize eq : some e = status at h
  induction h with
  | nil => contradiction
  | failed bad => cases eq; exact ⟨[],_,_,_,[],_,rfl,rfl,.nil,bad⟩
  | step got _ ih =>
    obtain ⟨before,tag,key,rest,earlier,last,rfl,rfl,good,bad⟩ := ih eq
    exact ⟨_::before,tag,key,rest,_ ++ earlier,last,rfl,(List.append_assoc ..).symm,.step got good,bad⟩

-- Derive the numeric edge from the first decoded path rather than
-- assuming that the caller supplied a matching bucket tag.
theorem Children.slots {dir batch xs t} (h : Children dir batch buckets xs t none) :
    ∀ edge ∈ xs, ∃ raw path id items calls, List.Sublist calls t ∧
      Probed dir batch edge.2 calls (.ok (some raw)) ∧ address raw = edge.2 ∧
      readBucket raw edge.1 = .ok ((path,id)::items) ∧
      Numbered.Dictionary.pathSlot path = Numbered.Dictionary.slotNumber edge.1 := by
  generalize eq : (none : Option String) = out at h
  induction h with
  | nil => simp
  | failed => contradiction
  | @step tag key xs left right body out read rest ih =>
    intro edge mem
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨raw,got,digest,parse⟩ := read.success
      obtain ⟨_,_,ne,aligned⟩ := bucket_inverse parse
      cases body with
      | nil => contradiction
      | cons pair items =>
        rcases pair with ⟨path,id⟩
        refine ⟨raw,path,id,items,left,List.sublist_append_left _ _,got,digest,parse,?_⟩
        rw [← Numbered.Dictionary.slot_number,aligned (path,id) (.head _)]
    · obtain ⟨raw,path,id,items,calls,sub,proof⟩ := ih eq edge tail
      exact ⟨raw,path,id,items,calls,sub.trans (List.sublist_append_right _ _),proof⟩

theorem edit_calls {dir v name first other g batch changes t p}
    (h : Script.Runs ((View.edit v name first other g batch changes).run dir) t (.ok p)) :
    ∃ tree more pre checks stageCalls final,
      t = pre ++ (checks ++ (stageCalls ++ final)) ∧
      Children dir more buckets (sortedByKey tree) checks none ∧
      Script.Runs ((stage more (snapshot ⟨first,other,sortedByKey tree⟩)).run dir)
        stageCalls (.ok (p.row.next,p.batch)) ∧
      Probed dir p.batch p.row.next final (.ok (some (snapshot p.target))) := by
  unfold View.edit at h
  obtain ⟨_,a,_,rfl,_,tail⟩ := split_run h
  obtain ⟨_,b,_,rfl,_,tail⟩ := split_run tail
  obtain ⟨_,c,_,rfl,_,tail⟩ := split_run tail
  obtain ⟨⟨tree,more⟩,d,_,rfl,_,tail⟩ := split_run tail
  obtain ⟨_,checks,_,rfl,scan,tail⟩ := split_run tail
  obtain ⟨⟨key,all⟩,body,final,rfl,staged,tail⟩ := split_run tail
  dsimp only at tail
  split at tail
  · cases tail
  · obtain ⟨_,files,row,_,_,got,_⟩ := target tail
    refine ⟨tree,more,a ++ b ++ c ++ d,checks,body,final,by simp [List.append_assoc],
      check_buckets scan,?_,?_⟩
    · rw [row,files]; exact staged
    · rw [row,files]; exact got

end Tig.Probe
