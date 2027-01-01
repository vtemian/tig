import Transfers

namespace Tig.Script
open Transfer

-- Each data request performs one Linux read or write. The ABI returns
-- the initialized bytes of a read and the actual count of a write.
@[extern "tig_call"]
private opaque host (op fd : UInt32) (data : @& ByteArray) : IO (UInt32 × UInt32 × ByteArray)

private def once (op : Op) (fd : UInt32) (data : ByteArray) : IO Reply := do
  let (error, value, bytes) ← host op.ctorIdx.toUInt32 fd data
  return ⟨error,value,bytes⟩

-- A descriptor may block or keep being interrupted. Every finite return
-- carries the machine's transcript, erased when compiling the program.
private partial def drive {α} (op : Op) (fd : UInt32) (m : Machine α) (s : α) :
    IO { out : Reply // ∃ t, Transfer.Runs m s t out } := do
  let r ← once op fd (m.request s)
  match h : m.step s r with
  | .done out => return ⟨out,_,.stop h⟩
  | .more next =>
    let result ← drive op fd m next
    return ⟨result.val, by
      obtain ⟨t,run⟩ := result.property
      exact ⟨(_,r)::t,.more h run⟩⟩

def Realized (q : Request) (r : Reply) : Prop :=
  match q.op with
  | .read => ∃ t, Transfer.Runs input ByteArray.empty t r
  | .write => (q.bytes = [] ∧ r.errno = 0) ∨
      ∃ t, Transfer.Runs output ⟨0,q.raw⟩ t r
  | _ => True

theorem read_stream {q r} (read : Request.op q = .read) (io : Realized q r)
    (ok : r.errno = 0) :
    ∃ t, Transfer.Runs input ByteArray.empty t r ∧ r.bytes = bytesIn t := by
  rw [Realized,read] at io
  obtain ⟨t,run⟩ := io
  exact ⟨t,run,received run ok⟩

theorem write_stream {fd r} {bytes : Bytes} (io : Realized ⟨.write,fd,bytes⟩ r) :
    ∃ t, (t = [] ∧ bytes = [] ∧ r.errno = 0 ∨ Transfer.Runs output ⟨0,pack bytes⟩ t r) ∧
      bytesOut t <+: bytes ∧ (r.errno = 0 → bytesOut t = bytes) := by
  change (unpack (pack bytes) = [] ∧ r.errno = 0) ∨
    (∃ t, Transfer.Runs output ⟨0,pack bytes⟩ t r) at io
  rw [unpack_pack] at io
  rcases io with ⟨rfl,ok⟩ | ⟨t,run⟩
  · exact ⟨[],.inl ⟨rfl,rfl,ok⟩,List.nil_prefix,fun _ => rfl⟩
  · exact ⟨t,.inr run,by simpa using sent run⟩

private def perform (q : Request) : IO { r : Reply // Realized q r } := do
  if h : q.op = .read then
    let result ← drive .read q.fd input ByteArray.empty
    return ⟨result.val,by rw [Realized,h]; exact result.property⟩
  else if h : q.op = .write then
    if empty : q.raw.size = 0 then
      have nil : q.bytes = [] := List.length_eq_zero_iff.mp ((Packed.length q.raw).trans empty)
      return ⟨⟨0,0,ByteArray.empty⟩,by rw [Realized,h]; exact .inl ⟨nil,rfl⟩⟩
    let result ← drive .write q.fd output ⟨0,q.raw⟩
    return ⟨result.val,by rw [Realized,h]; exact .inr result.property⟩
  else
    let result ← once q.op q.fd q.raw
    return ⟨result,by unfold Realized; split <;> first | trivial | contradiction⟩

def execute {α} (p : Script α) :
    IO { a : α // ∃ t, Runs p t a ∧ ∀ pair ∈ t, Realized pair.1 pair.2 } :=
  match p with
  | .done a => pure ⟨a,[],.done a,by simp⟩
  | .ask req k => do
    let r ← perform req
    let result ← execute (k r.val)
    return ⟨result.val, by
      obtain ⟨t,h,all⟩ := result.property
      exact ⟨(req,r.val)::t,.ask h,List.forall_mem_cons.mpr ⟨r.property,all⟩⟩⟩

end Tig.Script
