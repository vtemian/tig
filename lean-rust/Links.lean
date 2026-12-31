import Reservation

namespace Tig

theorem Backed.materialized {f batch id bytes} (h : Backed f batch id bytes) :
    overlay f batch id = some bytes := by
  rcases h.2.2 with staged | ⟨absent,disk⟩
  · simp [overlay,staged]
  · simp [overlay,absent,disk]

theorem Backed.unique {f batch id a b} (ha : Backed f batch id a) (hb : Backed f batch id b) :
    a = b := Option.some.inj (ha.materialized.symm.trans hb.materialized)

theorem snapshot_link {f batch id target}
    (h : Probe.inspect f (loadSnapshot batch id) = .ok target) :
    Backed f batch id (snapshot target) ∧ parentsOK target.first target.second ∧
      Checked true "" target.tree := by
  obtain ⟨bytes,read,parsed⟩ := Probe.sequence h
  rw [Probe.inspect_lift] at parsed
  obtain ⟨rfl,valid,entries⟩ := snapshot_inverse parsed
  exact ⟨load_backed read,valid,entries⟩

theorem bucket_link {f batch tag id items}
    (h : Probe.inspect f (child batch tag id) = .ok items) :
    Backed f batch id (bucket items) ∧ Checked false "" items ∧ items ≠ [] ∧
      ∀ p ∈ items, slot p.1 = tag := by
  obtain ⟨bytes,read,parsed⟩ := Probe.sequence h
  rw [Probe.inspect_lift] at parsed
  obtain ⟨rfl,valid,entries⟩ := bucket_inverse parsed
  exact ⟨load_backed read,valid,entries⟩

-- No assumption of collision resistance. Within one layer the decoder
-- ties the exact staged bytes to the proposal's checked target.
theorem prepare_link {f v batch r g p}
    (ok : Probe.inspect f (prepare v batch r g) = .ok p) :
    p.prior = v ∧ p.row = r ∧ p.batch = batch ∧ p.guardID = g ∧
    Probe.inspect f (loadSnapshot batch r.next) = .ok p.target := by
  unfold prepare at ok
  split at ok
  · contradiction
  · obtain ⟨_,_,rest⟩ := Probe.sequence ok
    obtain ⟨_,target,rest⟩ := Probe.sequence rest
    split at rest <;> cases rest
    exact ⟨rfl,rfl,rfl,rfl,target⟩

theorem edit_origin {f v name expected incoming g batch changes p}
    (fresh : Fresh f batch) (a : Fits expected) (other : Fits incoming)
    (firstFit : Fits p.target.first) (secondFit : Fits p.target.second)
    (ok : Probe.inspect f (View.edit v name expected incoming g batch changes) = .ok p) :
    ∃ tree, p.row.next = address (snapshot ⟨expected,incoming,tree⟩) ∧
      overlay f p.batch p.row.next = some (snapshot ⟨expected,incoming,tree⟩) ∧
      p.target.first = expected ∧ p.target.second = incoming ∧ pairs p.target.tree = pairs tree := by
  unfold View.edit at ok
  obtain ⟨_,_,h⟩ := Probe.sequence ok
  obtain ⟨_,_,h⟩ := Probe.sequence h
  obtain ⟨_,_,h⟩ := Probe.sequence h
  obtain ⟨⟨tree,b⟩,fold,h⟩ := Probe.sequence h
  obtain ⟨_,_,h⟩ := Probe.sequence h
  obtain ⟨⟨key,result⟩,stored,h⟩ := Probe.sequence h
  dsimp only at h
  split at h
  · contradiction
  · obtain ⟨_,row,batchEq,_,read⟩ := prepare_link h
    obtain ⟨id,_,_,disk⟩ := reserved (batch_fresh fresh fold) stored
    have same := (snapshot_link read).1.unique disk
    obtain ⟨bytes,_,parsed⟩ := Probe.sequence read
    rw [Probe.inspect_lift] at parsed
    rw [(snapshot_inverse parsed).1,same] at parsed
    refine ⟨sortedByKey tree,by rw [row]; exact id,by rw [row,batchEq]; exact disk.materialized,?_⟩
    have fields : frame p.target.first ++ (frame p.target.second ++ pairs p.target.tree) =
        frame expected ++ (frame incoming ++ pairs (sortedByKey tree)) := by
      simpa [snapshot,tagged,List.append_assoc] using same
    have split := text_exact expected (frame incoming ++ pairs (sortedByKey tree)) a.1 a.2
    rw [← fields] at split
    rw [text_exact _ _ firstFit.1 firstFit.2] at split
    obtain ⟨first,tail⟩ := Prod.mk.inj (Except.ok.inj split)
    have last := text_exact incoming (pairs (sortedByKey tree)) other.1 other.2
    rw [← tail, text_exact _ _ secondFit.1 secondFit.2] at last
    exact ⟨first, Prod.mk.inj (Except.ok.inj last)⟩

theorem disk_only {f key bytes} (h : Backed f [] key bytes) : f key = some bytes :=
  h.materialized

theorem cat_bytes {v : View} {f root path data}
    (h : Probe.inspect f (v.cat root path) = .ok data) :
    seen v.log root = true ∧ ∃ s b items id,
      Authenticated f root s ∧ s.tree.lookup (slot path) = some b ∧
      f b = some (bucket items) ∧ address (bucket items) = b ∧
      items.lookup path = some id ∧ f id = some (tagged "blob" data) ∧
      address (tagged "blob" data) = id := by
  obtain ⟨pub,s,b,items,id,rootRead,edge,itemRead,hit,backed⟩ := cat_path h
  simp [View.root,pub] at rootRead
  have obj := (bucket_link itemRead).1
  exact ⟨pub,s,b,items,id,snapshot_auth rootRead,edge,disk_only obj,obj.2.1,hit,
         disk_only backed,backed.2.1⟩

theorem checked_blobs {f batch items}
    (h : Probe.inspect f (checkBlobs batch items) = .ok ()) :
    ∀ p ∈ items, ∃ bytes, Backed f batch p.2 (tagged "blob" bytes) := by
  induction items with
  | nil => simp
  | cons pair more ih =>
    obtain ⟨_,first,rest⟩ := Probe.sequence h
    obtain ⟨_,body,_⟩ := Probe.sequence first
    intro p mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨_,payload_exact body⟩
    · exact ih rest _ old

inductive Matches {α β} (rel : α → β → Prop) : List α → List β → Prop where
  | nil : Matches rel [] []
  | cons {a b xs ys} : rel a b → Matches rel xs ys → Matches rel (a::xs) (b::ys)

def probeLaws : LawfulMonad Probe := LawfulMonad.mk' Probe
  (by
    intro α x
    induction x with
    | done | fail => rfl
    | read key next ih =>
      change Probe.read key (fun a => id <$> next a) = _
      exact congrArg (Probe.read key) (funext ih))
  (by intros; rfl)
  (by
    intro α β γ x f g
    induction x with
    | done | fail => rfl
    | read key next ih => exact congrArg (Probe.read key) (funext ih))

attribute [local instance] probeLaws

theorem listing {v : View} {f root out}
    (h : Probe.inspect f (v.entries root) = .ok out) :
    ∃ (s : Snapshot) (groups : List Entries), Probe.inspect f (v.root root) = .ok s ∧ out = sortedByKey groups.flatten ∧
      Matches (fun (edge : String × String) (items : Entries) =>
        Backed f [] edge.2 (bucket items) ∧ (∀ p ∈ items, slot p.1 = edge.1) ∧
        ∀ p ∈ items, ∃ bytes, Backed f [] p.2 (tagged "blob" bytes)) s.tree groups := by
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
    obtain ⟨disk,_,_,same⟩ := bucket_link loaded
    exact .cons ⟨disk,same,checked_blobs all⟩ (ih others tail)

end Tig
