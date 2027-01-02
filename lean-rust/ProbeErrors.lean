import Ordinary

namespace Tig

attribute [local instance] probeLaws

def Routine {α} (p : Probe α) := ∀ f, Ordinary (Probe.inspect f p)

namespace Routine
variable {α β : Type}

theorem done {a : α} : Routine (.done a) := fun _ => Ordinary.ok
theorem fail {e : String} (why : status e = 1) : Routine (α := α) (.fail e) :=
  fun _ => Ordinary.err why

theorem lift {x : Result α} (h : Ordinary x) : Routine (Probe.lift x) := by
  intro f
  rw [Probe.inspect_lift]
  exact h

theorem bind {p : Probe α} {k : α → Probe β}
    (h : Routine p) (tail : ∀ a, Routine (k a)) : Routine (p >>= k) := by
  intro f
  rw [Probe.inspect_bind]
  exact Ordinary.bind (h f) fun a => tail a f

theorem fold {p : β → α → Probe β} {xs : List α} {acc : β}
    (h : ∀ b a, Routine (p b a)) : Routine (xs.foldlM p acc) := by
  induction xs generalizing acc with
  | nil => exact done
  | cons a xs ih =>
    rw [List.foldlM_cons]
    exact bind (h _ _) fun _ => ih

theorem mapM {xs : List α} {k : α → Probe β} (h : ∀ a, Routine (k a)) :
    Routine (xs.mapM k) := by
  induction xs with
  | nil => exact done
  | cons a xs ih =>
    rw [List.mapM_cons]
    exact bind (h a) fun _ => bind ih fun _ => done

theorem forM {xs : List α} {k : α → Probe PUnit} (h : ∀ a, Routine (k a)) :
    Routine (ForM.forM xs k) := by
  induction xs with
  | nil => exact done
  | cons a xs ih =>
    rw [List.forM_cons]
    exact bind (h a) fun _ => ih

theorem loop {xs : List α} {acc : β} {k : α → β → Probe (ForInStep β)}
    (h : ∀ a b, Routine (k a b)) : Routine (ForIn.forIn xs acc k) := by
  induction xs generalizing acc with
  | nil => exact done
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply bind (h _ _)
    intro step
    cases step
    · exact done
    · exact ih

theorem get (key) : Routine (Probe.get key) := fun _ => Ordinary.ok

theorem file (batch key) : Routine (probeFile batch key) := by
  unfold probeFile
  split
  · exact fail (by decide)
  · split
    · exact done
    · exact get _

theorem fetchBytes (batch key) : Routine (fetch batch key) := by
  apply bind (file _ _)
  intro x
  cases x
  · exact fail (by decide)
  · exact done

theorem object (batch key) : Routine (loadObject batch key) :=
  bind (fetchBytes _ _) fun _ => lift (Ordinary.digest _ _)

theorem snapshot (batch key) : Routine (loadSnapshot batch key) :=
  bind (object _ _) fun _ => lift (Ordinary.snapshot _)

theorem stageBytes (batch data) : Routine (stage batch data) :=
  bind (file _ _) fun _ => bind (lift (Ordinary.reserveFileErrors _ _ _ _)) fun _ => done

theorem attach (index rows) : Routine (attachRows index rows) := by
  induction rows generalizing index with
  | nil => exact done
  | cons r rs ih =>
    rw [attachRows]
    split
    · exact bind done fun _ => bind (ih _) fun _ => done
    · exact bind (snapshot _ _) fun _ => bind (ih _) fun _ => done

theorem openStore : Routine openView := by
  apply bind (get _)
  intro data
  cases data
  · exact fail (by decide)
  · apply bind (lift (Ordinary.journal _))
    intro rows
    apply bind (attach _ _)
    intro bound
    split
    · exact done
    · exact fail (by decide)

theorem root (v : View) (key) : Routine (v.root key) := by
  unfold View.root
  split
  · exact snapshot _ _
  · exact fail (by decide)

theorem bucket (batch tag key) : Routine (child batch tag key) :=
  bind (object _ _) fun _ => lift (Ordinary.bucket _ _)

theorem blob (batch key) : Routine (payload batch key) :=
  bind (object _ _) fun _ => lift (Ordinary.tag (by decide))

theorem blobs (batch items) : Routine (checkBlobs batch items) :=
  forM fun _ => bind (blob _ _) fun _ => done

theorem entries (v : View) (key) : Routine (v.entries key) :=
  bind (root _ _) fun _ =>
    bind (mapM fun _ => bind (bucket _ _ _) fun _ => bind (blobs _ _) fun _ => done) fun _ => done

theorem readPath (v : View) (key path) : Routine (v.cat key path) := by
  apply bind (root _ _)
  intro s
  split
  · apply bind (bucket _ _ _)
    intro items
    split
    · exact blob _ _
    · exact fail (by decide)
  · exact fail (by decide)

theorem visitData (visited item) : Routine (visitBlob visited item) := by
  simp only [visitBlob,pure_bind]
  split
  · exact done
  · exact bind (blob _ _) fun _ => done

theorem visitGroup (visited item) : Routine (visitBucket visited item) := by
  simp only [visitBucket,pure_bind]
  split
  · exact done
  · exact bind (bucket _ _ _) fun _ => fold visitData

theorem audit (v : View) : Routine v.audit :=
  bind (fold fun _ _ => bind (root _ _) fun _ => fold visitGroup) fun _ => done

theorem current (v : View) (name) : Routine (v.current name) := by
  unfold View.current
  split
  · exact fail (by decide)
  · exact done

theorem queries (c : Command) (data : Bytes)
    (query : match c with
      | .head _ | .log _ | .recover | .list _ | .cat _ _ => True
      | _ => False) : Routine (c.plan data) := by
  cases c <;> try contradiction
  · exact bind openStore fun _ => bind (bind (current _ _) fun _ => done) fun _ => done
  · exact bind openStore fun _ => bind (bind (current _ _) fun _ => done) fun _ => done
  · exact bind openStore fun _ => bind (bind (audit _) fun _ => done) fun _ => done
  · exact bind openStore fun _ => bind (bind (entries _ _) fun _ => done) fun _ => done
  · exact bind openStore fun _ => bind (readPath _ _ _) fun _ => done

end Routine
end Tig
