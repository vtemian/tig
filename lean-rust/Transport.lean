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
private def drive {α} (op : Op) (fd : UInt32) (m : Machine α) (s : α) :
    IO { out : Reply // ∃ t, Transfer.Runs m s t out } := do
  let r ← once op fd (m.request s)
  match h : m.step s r with
  | .done out => return ⟨out,_,.stop h⟩
  | .more next =>
    let result ← drive op fd m next
    return ⟨result.val, by
      obtain ⟨t,run⟩ := result.property
      exact ⟨(_,r)::t,.more h run⟩⟩

partial_fixpoint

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

-- Each request in a completed transfer was actually issued by once,
-- on this descriptor, in the IO state left by the preceding request.
inductive Direct (op : Op) (fd : UInt32) : IO.RealWorld → Calls → IO.RealWorld → Prop where
  | nil (w) : Direct op fd w [] w
  | next {w mid v buf r tail} : once op fd buf w = EStateM.Result.ok r mid →
      Direct op fd mid tail v → Direct op fd w ((buf,r)::tail) v

private theorem driven {α} (op : Op) (fd : UInt32) (m : Machine α) :
    ∀ s w out v, drive op fd m s w = EStateM.Result.ok out v →
      ∃ t, Direct op fd w t v ∧ Transfer.Runs m s t out.val := by
  let Post := fun (s : α) (w : IO.RealWorld)
      (z : EStateM.Result IO.Error IO.RealWorld { out : Reply // ∃ t, Transfer.Runs m s t out }) =>
    ∀ out v, z = EStateM.Result.ok out v →
      ∃ t, Direct op fd w t v ∧ Transfer.Runs m s t out.val
  refine drive.fixpoint_induct op fd m (fun f => ∀ s w, Post s w (f s w)) ?_ ?_
  · refine Lean.Order.admissible_pi_apply
      (fun s (x : IO { out : Reply // ∃ t, Transfer.Runs m s t out }) => ∀ w, Post s w (x w))
      (fun s => ?_)
    let bottom (w : IO.RealWorld) : EStateM.Result IO.Error IO.RealWorld
        { out : Reply // ∃ t, Transfer.Runs m s t out } :=
      .error Classical.ofNonempty (Classical.choice ⟨w⟩)
    exact Lean.Order.admissible_pi_apply (β := fun w => Lean.Order.FlatOrder (bottom w))
      (Post s) (fun w => Lean.Order.admissible_flatOrder (Post s w) (by
        intro out v h
        cases h))
  · intro f ih s w out v h
    simp only [Bind.bind,Pure.pure,EStateM.bind] at h
    split at h
    · next r mid returned =>
      let finished (action : IO { r : Reply // ∃ t, Transfer.Runs m s t r }) :=
        action mid = EStateM.Result.ok out v
      change finished _ at h
      split at h
      · next body step =>
        cases h
        exact ⟨_,.next returned (.nil _),.stop step⟩
      · next next step =>
        unfold finished EStateM.bind at h
        split at h
        · next value ending result =>
          obtain ⟨t,calls,run⟩ := ih next mid value ending result
          cases h
          exact ⟨_,.next returned calls,.more step run⟩
        · contradiction
    · contradiction

-- The final reply is paired with all and only the lower-level calls.
-- Empty writes do not reach the adapter or change the IO world.
inductive Issued (q : Request) (w : IO.RealWorld) : Calls → Reply → IO.RealWorld → Prop where
  | read {t r v} : q.op = .read → Direct .read q.fd w t v →
      Transfer.Runs input ByteArray.empty t r → Issued q w t r v
  | empty : q.op = .write → q.raw.size = 0 → Issued q w [] ⟨0,0,ByteArray.empty⟩ w
  | write {t r v} : q.op = .write → q.raw.size ≠ 0 → Direct .write q.fd w t v →
      Transfer.Runs output ⟨0,q.raw⟩ t r → Issued q w t r v
  | other {r v} : q.op ≠ .read → q.op ≠ .write →
      once q.op q.fd q.raw w = EStateM.Result.ok r v → Issued q w [(q.raw,r)] r v

private theorem performed {q w result v} (h : perform q w = EStateM.Result.ok result v) :
    ∃ t, Issued q w t result.val v := by
  unfold perform at h
  split at h
  · next read =>
    simp only [Bind.bind,EStateM.bind] at h
    split at h
    · next value ending ret =>
      obtain ⟨t,calls,run⟩ := driven .read q.fd input ByteArray.empty w value ending ret
      cases h
      exact ⟨t,.read read calls run⟩
    · contradiction
  · next other =>
    split at h
    · next write =>
      split at h
      · next empty => cases h; exact ⟨[],.empty write empty⟩
      · next nonempty =>
        simp only [Bind.bind,EStateM.bind,Pure.pure,EStateM.pure] at h
        split at h
        · next value ending ret =>
          obtain ⟨t,calls,run⟩ := driven .write q.fd output ⟨0,q.raw⟩ w value ending ret
          cases h
          exact ⟨t,.write write nonempty calls run⟩
        · contradiction
    · next control =>
      simp only [Bind.bind,EStateM.bind] at h
      split at h
      · next reply ending ret => cases h; exact ⟨_,.other other control ret⟩
      · contradiction

theorem issued {q w result v}
    (h : execute (.ask q .done) w = EStateM.Result.ok result v) :
    ∃ t, Issued q w t result.val v := by
  simp only [execute,Bind.bind,EStateM.bind,Pure.pure,EStateM.pure] at h
  split at h
  · next value ending ret =>
    obtain ⟨t,run⟩ := performed ret
    cases h
    exact ⟨t,run⟩
  · contradiction

end Tig.Script
