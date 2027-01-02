import Audit

namespace Tig

private def lowerHex (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f')

set_option maxRecDepth 4096 in
private theorem byte_lower (b : UInt8) : (byteHex b).all lowerHex = true := by
  have digits : ∀ i : Fin 256, (byteHex i.val.toUInt8).all lowerHex = true := by decide
  simpa using digits ⟨b.toNat,b.toNat_lt⟩

theorem address_valid (xs : Bytes) : hexWord 64 (address xs) = true := by
  have words (bs : Bytes) : (bs.flatMap byteHex).all lowerHex = true := by
    induction bs with
    | nil => rfl
    | cons b tail ih => simp [byte_lower,ih]
  exact Bool.and_eq_true_iff.mpr ⟨by simp [address_length],words (SHA.digest xs)⟩

theorem Probe.chain {α β} {files p} {k : α → Probe β} {a b}
    (h : Probe.inspect files (p : Probe α) = .ok a)
    (tail : Probe.inspect files (k a : Probe β) = .ok b) :
    Probe.inspect files (p >>= k) = .ok b := by
  rw [Probe.inspect_bind,h]
  exact tail

theorem readable_object {f key bytes} (h : Backed f [] key bytes) :
    Probe.inspect f (loadObject [] key) = .ok bytes := by
  have present : f key = some bytes := by simpa using h.2.2
  simp [loadObject, fetch, probeFile, h.1, present]
  simp [Bind.bind, Except.bind,verified,h.2.1]

theorem readable_blob {f key data} (h : Backed f [] key (tagged "blob" data)) :
    Probe.inspect f (payload [] key) = .ok data := by
  apply Probe.chain (readable_object h)
  exact (Probe.inspect_lift _ _).trans (tag_exact _ _)

theorem readable_root {f key s} (h : Authenticated f key s) :
    Probe.inspect f (loadSnapshot [] key) = .ok s := by
  have disk : Backed f [] key (snapshot s) :=
    ⟨h.2.1 ▸ address_valid _,h.2.1,.inr ⟨rfl,h.1⟩⟩
  apply Probe.chain (readable_object disk)
  exact (Probe.inspect_lift _ _).trans h.2.2

-- Deduplication must not introduce additional probes for unpublished roots.
theorem unique_source {key : String} {xs : List String} (h : key ∈ unique xs) :
    key ∈ xs := by
  have fromPool (todo acc : List String)
      (mem : key ∈ List.eraseDupsBy.loop (· == ·) todo acc) : key ∈ todo ∨ key ∈ acc := by
    induction todo generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using mem
    | cons x tail ih =>
      rw [List.eraseDupsBy.loop] at mem
      split at mem
      · exact (ih _ mem).imp_left (List.mem_cons_of_mem _)
      · have rest := ih _ mem
        simp at rest ⊢
        grind
  unfold unique at h
  exact (fromPool xs [] (List.mem_mergeSort.mp h)).resolve_right (by simp)

namespace Audit

private theorem complete {α} {f : Probe.Files} {xs : List α}
    {step : Visited → α → Probe Visited} {visited}
    (each : ∀ x ∈ xs, ∀ prev, ∃ next, Probe.inspect f (step prev x) = .ok next) :
    ∃ final, Probe.inspect f (xs.foldlM step visited) = .ok final := by
  induction xs generalizing visited with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    obtain ⟨v,head⟩ := each x (by simp) visited
    obtain ⟨w,tail⟩ := ih (visited := v) (fun y hy => each y (by simp [hy]))
    rw [List.foldlM_cons]
    exact ⟨w,Probe.chain head tail⟩

theorem blob {f} {item : String × String} (h : BlobBacked f item.2) (prev) :
    ∃ next, Probe.inspect f (visitBlob prev item) = .ok next := by
  obtain ⟨bytes,read⟩ := h
  unfold visitBlob
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,Probe.chain (Probe.inspect_pure _ _) (Probe.chain (readable_blob read) rfl)⟩

theorem bucket {f edge} (h : BucketBacked f edge) (prev) :
    ∃ next, Probe.inspect f (visitBucket prev edge) = .ok next := by
  obtain ⟨items,raw,decoded,_,all⟩ := h
  have childRead : Probe.inspect f (child [] edge.1 edge.2) = .ok items := by
    apply Probe.chain (readable_object raw)
    exact (Probe.inspect_lift _ _).trans decoded
  unfold visitBucket
  split
  · exact ⟨_,rfl⟩
  · obtain ⟨w,tail⟩ := complete (xs := items) (step := visitBlob)
      (visited := {prev with buckets := edge :: prev.buckets})
      (fun x mem => blob (all x mem).2)
    exact ⟨w,Probe.chain (Probe.inspect_pure _ _) (Probe.chain childRead tail)⟩

end Audit

theorem audit_complete {f v} (readable : ∀ event ∈ View.log v, TreeBacked f event.next) :
    Probe.inspect f v.audit = .ok v.refs := by
  unfold View.audit
  suffices ∃ final, Probe.inspect f
      ((unique (v.log.map Event.next)).foldlM (fun a key => do
        let s ← v.root key
        s.tree.foldlM visitBucket a) ({} : Visited)) = .ok final by
    obtain ⟨w,h⟩ := this
    exact Probe.chain h rfl
  apply Audit.complete
  intro key mem prev
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (unique_source mem)
  obtain ⟨s,auth,edges⟩ := readable e he
  have seenKey : seen v.log e.next = true := List.any_eq_true.mpr ⟨e,he,by simp⟩
  have root : Probe.inspect f (v.root e.next) = .ok s := by
    simpa [View.root,seenKey] using readable_root auth
  obtain ⟨w,tail⟩ := Audit.complete (xs := s.tree) (step := visitBucket) (visited := prev)
    (fun edge h => Audit.bucket (edges edge h))
  exact ⟨w,Probe.chain root tail⟩

theorem audit_iff {f v refs} :
    Probe.inspect f (View.audit v) = .ok refs ↔
      refs = v.refs ∧ ∀ event ∈ v.log, TreeBacked f event.next := by
  exact ⟨audit_all,by rintro ⟨rfl,h⟩; exact audit_complete h⟩

-- A completed run against one stable file map cannot reject a readable graph.
theorem Probe.real_audit_iff {dir t v result f refs} (names : Probe.Names f)
    (run : Script.Runs (Probe.run dir (View.audit v)) t result) (io : Probe.Reads dir f t) :
    result = .ok refs ↔ refs = v.refs ∧ ∀ event ∈ v.log, TreeBacked f event.next := by
  rw [← Probe.reads_refine _ names run io]
  exact audit_iff

end Tig
