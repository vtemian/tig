import PartialIO
import Terminal

namespace Tig.Transfer

theorem Between.extend {α m} {s last next : α} {pre r}
    (progress : Between m s pre last) (go : m.step last r = .more next) :
    Between m s (pre ++ [(m.request last,r)]) next := by
  induction progress with
  | start => exact .more go .start
  | more step _ ih => exact .more step (ih go)

namespace Received

-- The host owns the buffer. On success it copies only initialized bytes
-- and reports their count. No assumption on bytes after that prefix.
def Answer (cap : Nat) (buffer : Bytes) (r : Reply) :=
  buffer.length = cap ∧ (r.errno = 0 →
    r.value.toNat = r.raw.size ∧ r.value.toNat ≤ cap ∧
    r.bytes = buffer.take r.value.toNat)

def Accumulated (cap : Nat) (pre : Calls) (acc : ByteArray) :=
  Between input ByteArray.empty pre acc ∧ unpack acc = bytesIn pre ∧
    ∀ c ∈ pre, c.1 = ByteArray.empty ∧ ∃ buffer, Answer cap buffer c.2

theorem initial (cap : Nat) :
    Accumulated cap [] ByteArray.empty ∧ (List.replicate cap (0 : UInt8)).length = cap :=
  ⟨⟨.start,rfl,by simp⟩,List.length_replicate⟩

theorem sizes :
    (Accumulated 4096 [] ByteArray.empty ∧
      (List.replicate 4096 (0 : UInt8)).length = 4096) ∧
    (Accumulated 32768 [] ByteArray.empty ∧
      (List.replicate 32768 (0 : UInt8)).length = 32768) :=
  ⟨initial _,initial _⟩

variable {cap : Nat} {pre : Calls} {acc : ByteArray} {r : Reply} {buffer : Bytes}

private theorem preserve (h : Accumulated cap pre acc) (host : Answer cap buffer r)
    {next : ByteArray} (go : input.step acc r = .more next) :
    Accumulated cap (pre ++ [(ByteArray.empty,r)]) next := by
  have more := h.1.extend go
  refine ⟨more,more.buffered,?_⟩
  intro c mem
  rcases List.mem_append.mp mem with old | new
  · exact h.2.2 c old
  · obtain rfl := List.mem_singleton.mp new
    exact ⟨rfl,buffer,host⟩

theorem read (h : Accumulated cap pre acc) (host : Answer cap buffer r)
    (ok : r.errno = 0) (positive : 0 < r.value.toNat) :
    ∃ next, input.step acc r = .more next ∧
      Accumulated cap (pre ++ [(ByteArray.empty,r)]) next ∧
      unpack next = unpack acc ++ buffer.take r.value.toNat ∧
      (unpack next).length = (unpack acc).length + r.value.toNat ∧ buffer.length = cap := by
  obtain ⟨count,bound,slice⟩ := host.2 ok
  have size : r.raw.size ≠ 0 := by omega
  have more : ∃ next, input.step acc r = .more next := by simp [input,ok,size]
  obtain ⟨next,go⟩ := more
  have seen := preserve h host go
  have added : unpack next = unpack acc ++ buffer.take r.value.toNat := by
    rw [seen.2.1,h.2.1,← slice]
    simp [bytesIn,ok]
  exact ⟨next,go,seen,added,by rw [added,List.length_append,List.length_take,host.1,
    Nat.min_eq_left bound],host.1⟩

theorem retry (h : Accumulated cap pre acc) (host : Answer cap buffer r)
    (eintr : r.errno = 4) :
    input.step acc r = .more acc ∧ Accumulated cap (pre ++ [(ByteArray.empty,r)]) acc ∧
      bytesIn (pre ++ [(ByteArray.empty,r)]) = bytesIn pre ∧ buffer.length = cap := by
  have go : input.step acc r = .more acc := by simp [input,eintr]
  have seen := preserve h host go
  exact ⟨go,seen,seen.2.1.symm.trans h.2.1,host.1⟩

-- A cut can be observed even if read never returns.
theorem pending {fd w u} (cut : Script.During .read fd input ByteArray.empty w pre acc u)
    (host : ∀ c ∈ pre, ∃ buf, Answer cap buf c.2) (prior : Calls) :
    Accumulated cap pre acc ∧ input.request acc = ByteArray.empty ∧
      bytesIn (prior ++ pre) = bytesIn prior ++ unpack acc ∧
      Script.Direct .read fd w pre u := by
  have stored : unpack acc = bytesIn pre := cut.2.buffered
  refine ⟨⟨cut.2,stored,?_⟩,rfl,by simp [stored,bytesIn],cut.1⟩
  intro c mem
  refine ⟨?_,host c mem⟩
  exact empty cut.2 c mem
where
  empty {a b t} (p : Between input a t b) : ∀ c ∈ t, c.1 = ByteArray.empty := by
    induction p with
    | start => simp
    | more _ _ ih => exact List.forall_mem_cons.mpr ⟨rfl,ih⟩

theorem returned {q w calls out v} (actual : Script.Issued q w calls out v)
    (op : q.op = .read) (prior : Calls) :
    ∃ pre acc r, calls = pre ++ [(ByteArray.empty,r)] ∧
      Between input ByteArray.empty pre acc ∧ unpack acc = bytesIn pre ∧
      bytesIn (prior ++ calls) = bytesIn prior ++ unpack acc ∧ r.errno ≠ 4 ∧
      ((r.errno = 0 ∧ r.raw.size = 0 ∧ out = ⟨0,0,acc⟩ ∧ out.bytes = bytesIn calls) ∨
       (r.errno ≠ 0 ∧ out = ⟨r.errno,0,ByteArray.empty⟩)) := by
  have success := actual.read_bytes op
  cases actual with
  | read _ _ run =>
    obtain ⟨pre,acc,r,eq,part,total,last,result⟩ := consumed run prior
    refine ⟨_,_,_,eq,part,part.buffered,total,last,?_⟩
    rcases result with ⟨ok,eof,rfl⟩ | err
    · exact .inl ⟨ok,eof,rfl,success rfl⟩
    · exact .inr err
  | empty wrong _ | write wrong _ _ _ => rw [op] at wrong; contradiction
  | other => contradiction

end Received
end Tig.Transfer
