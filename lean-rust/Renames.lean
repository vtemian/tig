import Unicode

namespace Tig.Renames

-- Model the object namespace under successful whole-buffer writes and
-- atomic replacement. The first component remembers the staged bytes.
private abbrev State := Bytes × Probe.Files

private def request (st : State) (q : Request) : State :=
  match q.op with
  | .write => (q.bytes,st.2)
  | .rename => (st.1,fun key => if utf8 key = q.bytes then some st.1 else st.2 key)
  | _ => st

-- Use only on the completed object subtrace, before journal installation.
def image (f : Probe.Files) (t : Trace) : Probe.Files :=
  (t.foldl (fun st pair => request st pair.1) ([],f)).2

private def step (st : State) (s : Step) := request st (s.request 0 0)

private theorem project {dir tmp ss t last} (done : Step.Completed dir tmp ss t last)
    (st : State) :
    t.foldl (fun acc pair => request acc pair.1) st = ss.foldl step st := by
  induction done generalizing st with
  | nil => rfl
  | @cons tmp s r ss t last _ _ ih =>
    rw [List.foldl_cons,List.foldl_cons,ih]
    cases s <;> rfl

def replacements (xs : Batch) := xs.flatMap fun p => Step.replace p.1 p.2

def ordered (batch : Batch) := batch.mergeSort (fun a b => a.1 ≤ b.1)

private theorem one (st : State) (key : String) (data : Bytes) :
    (Step.replace key data).foldl step st =
      (data,fun q => if q = key then some data else st.2 q) := by
  change (unpack (pack data),fun q => if utf8 q = unpack (pack (utf8 key)) then
    some (unpack (pack data)) else st.2 q) = _
  rw [unpack_pack,unpack_pack]
  have same (q : String) : utf8 q = utf8 key ↔ q = key :=
    ⟨fun h => utf8_injective h,congrArg utf8⟩
  simp only [same]

private theorem many (xs : Batch) (st : State) :
    ((replacements xs).foldl step st).2 = overlay st.2 xs.reverse := by
  induction xs generalizing st with
  | nil => rfl
  | cons p xs ih =>
    change (((Step.replace p.1 p.2) ++ replacements xs).foldl step st).2 = _
    rw [List.foldl_append,one,ih]
    funext q
    rw [overlay,overlay,List.reverse_cons,List.lookup_append]
    cases xs.reverse.lookup q with
    | some => rfl
    | none =>
      by_cases same : q = p.1
      · simp [List.lookup,same]
      · simp [List.lookup,same,beq_eq_false_iff_ne.mpr same]

-- A prefix can have at most one unfinished replacement. Its write, fsync
-- or close may be observable, but it has not changed the named objects.
private theorem split_objects {xs : Batch} {pre : List Step} (h : pre <+: replacements xs) :
    ∃ kept tail, kept <+: xs ∧ pre = replacements kept ++ tail ∧ tail.length < 6 ∧
      ∀ st : State, (tail.foldl step st).2 = st.2 := by
  induction xs generalizing pre with
  | nil =>
    have eq : pre = [] := List.prefix_nil.mp h
    exact ⟨[],[],List.nil_prefix,eq,by decide,fun _ => rfl⟩
  | cons p xs ih =>
    change pre <+: Step.replace p.1 p.2 ++ replacements xs at h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append _ _) with small | more
    · simp [Step.replace,List.prefix_cons_iff] at small
      rcases small with rfl | ⟨_,rfl,rfl | ⟨_,rfl,rfl | ⟨_,rfl,rfl | ⟨_,rfl,rfl |
        ⟨_,rfl,rfl | ⟨_,rfl,rfl⟩⟩⟩⟩⟩⟩
      all_goals first
        | exact ⟨[p],[],List.prefix_append [p] xs,rfl,by decide,fun _ => rfl⟩
        | exact ⟨[],_,List.nil_prefix,rfl,by simp,fun _ => rfl⟩
    · obtain ⟨rest,eq⟩ := more
      have sub : rest <+: replacements xs := by
        obtain ⟨suffix,a⟩ := h
        rw [← eq,List.append_assoc] at a
        exact ⟨suffix,List.append_cancel_left a⟩
      obtain ⟨kept,tail,front,part,short,untouched⟩ := ih sub
      refine ⟨p::kept,tail,List.prefix_cons_iff.mpr (.inr ⟨_,rfl,front⟩),?_,short,untouched⟩
      rw [← eq,part,← List.append_assoc]
      rfl

private theorem permute {xs ys : Batch} (perm : xs.Perm ys)
    (keys : (ys.map Prod.fst).Nodup) (f : Probe.Files) : overlay f xs = overlay f ys := by
  funext k
  have same : xs.lookup k = ys.lookup k := by
    cases hit : xs.lookup k with
    | some => exact (member_lookup keys (perm.mem_iff.mp (lookup_member hit))).symm
    | none =>
      exact (List.lookup_eq_none_iff.mpr fun p mem =>
        List.lookup_eq_none_iff.mp hit p (perm.mem_iff.mpr mem)).symm
  rw [overlay,overlay,same]

theorem partial_objects {f batch dir tmp pre t last}
    (fresh : Fresh f batch) (front : pre <+: objectSteps batch)
    (done : Step.Completed dir tmp pre t last) :
    ∃ kept tail, kept <+: ordered batch ∧ pre = replacements kept ++ tail ∧
      tail.length < 6 ∧ image f t = overlay f kept ∧ Extends f (image f t) := by
  obtain ⟨kept,tail,headPart,eq,short,untouched⟩ :=
    split_objects (xs := ordered batch) front
  have perm : (ordered batch).Perm batch := List.mergeSort_perm _ _
  have keys := (perm.symm.map Prod.fst).nodup fresh.unique
  have unique := keys.sublist (headPart.sublist.map Prod.fst)
  have sub : kept ⊆ batch := fun _ h => perm.mem_iff.mp (headPart.subset h)
  have visible : image f t = overlay f kept := by
    rw [image,project done,eq,List.foldl_append,untouched,many]
    exact permute (List.reverse_perm kept) unique f
  exact ⟨kept,tail,headPart,eq,short,visible,by rw [visible]; exact fresh.preserves sub⟩

theorem installed_objects {f batch dir tmp t last}
    (fresh : Fresh f batch) (done : Step.Completed dir tmp (objectSteps batch) t last) :
    image f t = overlay f batch ∧ Extends f (image f t) := by
  have perm : (ordered batch).Perm batch := List.mergeSort_perm _ _
  have visible : image f t = overlay f batch := by
    rw [image,project done]
    change ((replacements (ordered batch)).foldl step ([],f)).2 = _
    rw [many]
    exact permute ((List.reverse_perm _).trans perm) fresh.unique f
  exact ⟨visible,by rw [visible]; exact fresh.preserves (.refl _)⟩

theorem receipt_objects {p : Proposal} {f dir t reply}
    (fresh : Fresh f p.batch)
    (ack : Script.Runs (finish dir (.ok (.publish p))) t (.ok reply)) :
    ∃ objects rest fd, t = objects ++ rest ∧ Step.Completed dir 0 (objectSteps p.batch) objects fd ∧
      image f objects = overlay f p.batch ∧ Extends f (image f objects) := by
  obtain ⟨_,_,done⟩ := receipt_trace ack
  unfold Step.program at done
  rw [List.append_assoc,List.append_assoc] at done
  obtain ⟨objects,rest,fd,eq,placed,_⟩ := Step.cut done
  exact ⟨objects,rest,fd,eq,placed,installed_objects fresh placed⟩

end Tig.Renames
