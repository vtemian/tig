import Unicode

namespace Tig

attribute [local instance] probeLaws

-- Retain the successful decode for each listed group. Equal stored bytes
-- then give equal maps by determinism, with no bound on unrelated files.
private def ListedGroup (f : Probe.Files) (edge : String × String) (items : Entries) :=
  Backed f [] edge.2 (bucket items) ∧ readBucket (bucket items) edge.1 = .ok items ∧
    ∀ p ∈ items, BlobBacked f p.2

private theorem listed_groups {f v key out}
    (h : Probe.inspect f (View.entries v key) = .ok out) :
    ∃ (s : Snapshot) (groups : List Entries), Probe.inspect f (v.root key) = .ok s ∧
      out = sortedByKey groups.flatten ∧ Matches (ListedGroup f) s.tree groups := by
  obtain ⟨s,read,tail⟩ := Probe.sequence h
  obtain ⟨groups,each,done⟩ := Probe.sequence tail
  cases done
  refine ⟨s,groups,read,rfl,?_⟩
  clear h tail read
  generalize s.tree = tree at each ⊢
  induction tree generalizing groups with
  | nil => cases each; exact .nil
  | cons edge more ih =>
    rw [List.mapM_cons] at each
    obtain ⟨items,one,rest⟩ := Probe.sequence each
    obtain ⟨others,tail,result⟩ := Probe.sequence rest
    cases result
    obtain ⟨entries,loaded,checks⟩ := Probe.sequence one
    obtain ⟨⟨⟩,all,r⟩ := Probe.sequence checks
    cases r
    obtain ⟨raw,stored,decode⟩ := Probe.sequence loaded
    rw [Probe.inspect_lift] at decode
    obtain ⟨rfl,_⟩ := bucket_inverse decode
    exact .cons ⟨load_backed stored,decode,checked_blobs all⟩ (ih others tail)

private theorem listed_lookup {f tree groups path value}
    (rel : Matches (ListedGroup f) tree groups) (keys : (tree.map Prod.fst).Nodup)
    (order : ((sortedByKey groups.flatten).map Prod.fst).Nodup)
    (prior : OriginalAt f tree path value) :
    (sortedByKey groups.flatten).lookup path = value := by
  cases value with
  | some id =>
    rcases prior with ⟨_,bad⟩ | ⟨b,items,edge,obj,read,hit⟩
    · contradiction
    obtain ⟨group,mem,back,decode,_⟩ := rel.left _ (lookup_member edge)
    change readBucket (bucket group) (slot path) = .ok group at decode
    rw [obj.unique back,decode] at read
    cases read
    exact member_lookup order (List.mem_mergeSort.mpr
      (List.mem_flatten.mpr ⟨_,mem,lookup_member hit⟩))
  | none =>
    apply List.lookup_eq_none_iff.mpr
    rintro ⟨k,id⟩ inside
    apply bne_iff_ne.mpr
    change path ≠ k
    intro eq
    subst k
    obtain ⟨group,mem,hit⟩ := List.mem_flatten.mp (List.mem_mergeSort.mp inside)
    obtain ⟨⟨tag,b⟩,edge,back,decode,_⟩ := rel.right group mem
    have same : slot path = tag := (bucket_inverse decode).2.2.2 (path,id) hit
    subst tag
    have found := member_lookup keys edge
    rcases prior with ⟨absent,_⟩ | ⟨other,items,which,obj,read,gone⟩
    · rw [absent] at found; contradiction
    have eq := Option.some.inj (which.symm.trans found)
    subst other
    change readBucket (bucket group) (slot path) = .ok group at decode
    rw [obj.unique back,decode] at read
    cases read
    exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp gone _ hit) rfl

private theorem after_read {α β} {files p} {k : α → Probe β} {a result}
    (h : Probe.inspect files (p : Probe α) = .ok a)
    (tail : Probe.inspect files (k a) = result) :
    Probe.inspect files (p >>= k) = result := by
  rw [Probe.inspect_bind,h]
  exact tail

theorem ValueAt.read {f g s path data key w}
    (value : ValueAt f s path data) (auth : Authenticated f key s)
    (keep : Extends f g) (pub : seen (View.log w) key = true) :
    Probe.inspect g (w.cat key path) = expectedRead data := by
  obtain ⟨whereAt,stored⟩ := value
  have root : Probe.inspect g (w.root key) = .ok s := by
    simpa [View.root,pub] using readable_root (keep.auth auth)
  unfold View.cat
  apply after_read root
  rcases whereAt with ⟨missing,deleted⟩ | ⟨b,items,edge,obj,decode,hit⟩
  · cases data with
    | none => simp only [missing]; rfl
    | some => contradiction
  · have read : Probe.inspect g (child [] (slot path) b) = .ok items := by
      apply Probe.chain (readable_object (keep.backed obj))
      exact (Probe.inspect_lift _ _).trans decode
    simp only [edge]
    apply after_read read
    cases data with
    | none => simp only [hit]; rfl
    | some bytes =>
      simp only [hit]
      exact readable_blob (keep.backed (stored bytes rfl))

def ListedValue (f : Probe.Files) (v : View) (key path : String) (out : Entries)
    (data : Option Bytes) :=
  out.lookup path = data.map blobKey ∧ Probe.inspect f (v.cat key path) = expectedRead data ∧
    ∀ g w, Extends f g → Probe.inspect g openView = .ok w → seen w.log key = true →
      Readback g w key path data

-- No prior recovery or global closure premise. This one listing checked
-- the root and every referenced bucket and blob, including empty blobs.
theorem listing_closed {f v key out}
    (ok : Probe.inspect f (View.entries v key) = .ok out) :
    seen v.log key = true ∧ TreeBacked f key ∧
      ∀ path, ∃ data, ListedValue f v key path out data := by
  have order := (listing_shape ok).2.1
  obtain ⟨s,groups,read,rfl,rel⟩ := listed_groups ok
  obtain ⟨pub,auth⟩ := read_parent read
  have closed : TreeBacked f key := by
    refine ⟨s,auth,?_⟩
    intro edge mem
    obtain ⟨items,_,back,decode,blobs⟩ := rel.left edge mem
    obtain ⟨_,_,ne,slots⟩ := bucket_inverse decode
    exact ⟨items,back,decode,ne,fun p h => ⟨slots p h,blobs p h⟩⟩
  refine ⟨pub,closed,?_⟩
  intro path
  obtain ⟨data,value⟩ := closed.value auth path
  have keys := (snapshot_inverse auth.2.2).2.2.keys
  refine ⟨data,listed_lookup rel keys order value.1,value.read auth (.refl _) pub,?_⟩
  intro g w keep opened visible
  have answer := value.read auth keep visible
  exact ⟨answer,reports_cat (names_consistent _) opened answer⟩

def FileConflict (f : Probe.Files) (v : View) (shared expected incoming : String)
    (b x y : Entries) :=
  ∃ path a l r, x.lookup path ≠ b.lookup path ∧ y.lookup path ≠ b.lookup path ∧
    x.lookup path ≠ y.lookup path ∧ ListedValue f v shared path b a ∧
    ListedValue f v expected path x l ∧ ListedValue f v incoming path y r ∧
    l ≠ a ∧ r ≠ a ∧ l ≠ r

-- Choose the very path that caused the planner refusal. Its three answers
-- are pairwise distinct, with absence distinguished from present [].
theorem stored_conflict {f v shared expected incoming b x y}
    (baseRead : Probe.inspect f (View.entries v shared) = .ok b)
    (left : Probe.inspect f (v.entries expected) = .ok x)
    (right : Probe.inspect f (v.entries incoming) = .ok y)
    (fail : plan b x y = .error "conflict") :
    FileConflict f v shared expected incoming b x y := by
  obtain ⟨path,lx,ry,xy⟩ := (plan_conflict b x y).mp fail
  obtain ⟨a,old⟩ := (listing_closed baseRead).2.2 path
  obtain ⟨l,ours⟩ := (listing_closed left).2.2 path
  obtain ⟨r,theirs⟩ := (listing_closed right).2.2 path
  refine ⟨path,a,l,r,lx,ry,xy,old,ours,theirs,?_,?_,?_⟩
  · exact fun eq => lx (by rw [ours.1,old.1,eq])
  · exact fun eq => ry (by rw [theirs.1,old.1,eq])
  · exact fun eq => xy (by rw [ours.1,theirs.1,eq])

-- A matched CAS and selected base exclude the two earlier refusal sites.
-- Leave a failed result-ID guard separate from a genuine path conflict.
theorem merge_compared {f v name expected incoming guard shared}
    (opened : Probe.inspect f openView = .ok v)
    (current : head name v.log = some expected)
    (found : base v.log expected incoming = .ok shared)
    (bad : Probe.inspect f (v.mergeInto name expected incoming guard) = .error "conflict") :
    ∃ b x y, Probe.inspect f (v.entries shared) = .ok b ∧
      Probe.inspect f (v.entries expected) = .ok x ∧ Probe.inspect f (v.entries incoming) = .ok y ∧
      (FileConflict f v shared expected incoming b x y ∨
        ∃ edits, plan b x y = .ok edits ∧ WrongCandidate f v expected incoming guard [] edits) := by
  cases merge_cause opened bad with
  | mergeCAS _ stale => exact False.elim (stale current)
  | noBase _ _ _ missing =>
    obtain ⟨a,b,only⟩ := (base_exact opened _ _ _).mp found
    exact False.elim (missing ⟨a,b,shared,only⟩)
  | compared _ _ _ chosen rb rx ry why =>
    rw [Except.ok.inj (chosen.symm.trans found)] at rb
    refine ⟨_,_,_,rb,rx,ry,?_⟩
    rcases why with divergent | wrong
    · exact .inl (stored_conflict rb rx ry ((plan_conflict _ _ _).mpr divergent))
    · exact .inr wrong

end Tig
