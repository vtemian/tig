import WireExtension

namespace Tig.Numbered.WireSeals
open Correspondence WireFrame

def checksum (prev : Bytes) (e : WireEvent) :=
  utf8 (address (tagged "event" (field prev ++
    (field e.name ++ (field e.expected ++ field e.next)))))

def Sealed (prev : Bytes) : List WireEvent → Bytes → Prop
  | [], footer => prev = footer
  | e::es, footer => (e.stamp = e.calculated ∧ e.calculated = checksum prev e) ∧
      Sealed e.stamp es footer

variable {a b : Dictionary} {es : List WireEvent} {rs : List Entry}
  {prev footer : Bytes} {rows : List Row}

theorem extend {e} (ok : Sealed prev es footer)
    (same : e.stamp = e.calculated) (valid : e.calculated = checksum footer e) :
    Sealed prev (es ++ [e]) e.stamp := by
  induction es generalizing prev with
  | nil => change prev = footer at ok; subst prev; exact ⟨⟨same,valid⟩,rfl⟩
  | cons _ _ ih => exact ⟨ok.1,ih ok.2⟩

theorem chain (xs : List Row) :
    Sealed [] (sequence xs).reverse (utf8 (lastSeal "" xs.reverse)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [← Correspondence.last,sequence,List.reverse_cons]
    exact extend (e := event x (lastSeal "" xs.reverse)) ih rfl rfl

theorem recognized {raw} (read : readLog raw = .ok rows) :
    raw = (magic ++ prefixRows "" rows) ++ (frame "" ++ frame (lastSeal "" rows)) ∧
    Sealed [] (written rows).reverse (utf8 (lastSeal "" rows)) :=
  ⟨(LogCodec.anchored read).2,by simpa [written] using chain rows.reverse⟩

private theorem spell {xs n} (hit : a.lookup xs = some n) : a.bytesOf n = xs := by
  simp [Dictionary.bytesOf,(a.faithful _ _).mp hit]

-- The cursor walks forward on independent wire fields. The disk
-- digest predicate consumes numbered rows in the opposite order.
theorem rows_sealed {rest} (fields : RowFields a es rest rs prev)
    (valid : Sealed [] es footer) :
    Sealed prev rest footer ∧ Disk.Digests a.sealOf rs.reverse := by
  induction fields with
  | start => exact ⟨valid,by simp [Disk.Digests]⟩
  | @step e tail rows last r _ name was next _ before _ calculated ih =>
    obtain ⟨⟨⟨_,actual⟩,remain⟩,done⟩ := ih
    rw [List.reverse_append]
    refine ⟨remain,List.forall_mem_cons.mpr ⟨?_,done⟩⟩
    rw [actual] at calculated
    unfold Disk.digest Dictionary.sealOf
    simp only [spell before,spell name,spell was,spell next]
    exact (congrArg (fun x : Option Nat => x.getD 0) calculated).symm

theorem digests {raw stamp ids} (read : readLog raw = .ok rows)
    (replay : Replayed a b (written rows).reverse (utf8 (lastSeal "" rows)) rs stamp ids) :
    Disk.Digests b.sealOf rs := by
  simpa using (rows_sealed replay.fields (recognized read).2).2

theorem published {front stamp r row dir pending t}
    (write : Extended front rows stamp a rs b r row dir pending t) :
    Disk.Digests b.sealOf (r::rs) := by
  have eq : utf8 (lastSeal "" (rows ++ [row])) = utf8 (row.seal stamp) := by
    have last := Correspondence.last (rows ++ [row]).reverse
    rw [List.reverse_reverse] at last
    exact last.symm.trans write.opened.framed
  apply digests (a := a) (stamp := utf8 (row.seal stamp))
    (ids := (r::rs).map Entry.next) write.read
  rw [eq]
  exact write.replay

end Tig.Numbered.WireSeals
