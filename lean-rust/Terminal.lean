import Calls

namespace Tig.Transfer

theorem Runs.terminal {α m} {s : α} {calls result} (run : Runs m s calls result) :
    ∃ pre last r, calls = pre ++ [(m.request last,r)] ∧ Between m s pre last ∧
      m.step last r = .done result := by
  induction run with
  | stop step => exact ⟨[],_,_,rfl,.start,step⟩
  | more step _ ih =>
    obtain ⟨pre,last,r,rfl,part,done⟩ := ih
    exact ⟨_::pre,last,r,rfl,.more step part,done⟩

-- Include the input consumed before an error, even though its bytes
-- are not returned to the caller. EOF is an empty initialized buffer.
theorem consumed {calls out} (run : Runs input ByteArray.empty calls out) (prior : Calls) :
    ∃ pre acc r, calls = pre ++ [(ByteArray.empty,r)] ∧ Between input ByteArray.empty pre acc ∧
      bytesIn (prior ++ calls) = bytesIn prior ++ unpack acc ∧ r.errno ≠ 4 ∧
      ((r.errno = 0 ∧ r.raw.size = 0 ∧ out = ⟨0,0,acc⟩) ∨
       (r.errno ≠ 0 ∧ out = ⟨r.errno,0,ByteArray.empty⟩)) := by
  obtain ⟨pre,acc,r,rfl,between,done⟩ := run.terminal
  have prefixBytes : unpack acc = bytesIn pre := between.buffered
  refine ⟨pre,acc,r,rfl,between,?_⟩
  simp only [input] at done
  split at done
  · contradiction
  · next real =>
    split at done
    · next err =>
      cases done
      exact ⟨by simp [prefixBytes,bytesIn,err],real,.inr ⟨err,rfl⟩⟩
    · next ok =>
      split at done
      · next endOfFile =>
        cases done
        have nil : r.bytes = [] := List.eq_nil_of_length_eq_zero ((Packed.length _).trans endOfFile)
        exact ⟨by simp [prefixBytes,bytesIn,nil],real,.inl ⟨by simpa using ok,endOfFile,rfl⟩⟩
      · contradiction

def GaveUp (s : Pending) (r out : Reply) : Prop :=
  r.errno ≠ 4 ∧
    ((r.errno ≠ 0 ∧ out.errno = r.errno) ∨
     (r.errno = 0 ∧ (r.value = 0 ∨ s.left.size < r.value.toNat) ∧ out.errno = 5))

theorem failed_write {buf calls out} (run : Runs output ⟨0,buf⟩ calls out)
    (failed : out.errno ≠ 0) :
    ∃ (pre : Calls) (last : Pending) (r : Reply),
      calls = pre ++ [(last.left,r)] ∧ Between output ⟨0,buf⟩ pre last ∧
      bytesOut pre ++ unpack last.left = unpack buf ∧
      last.count = (bytesOut pre).length ∧ GaveUp last r out ∧
      out.value = (min last.count (2^32-1)).toUInt32 := by
  obtain ⟨pre,last,r,rfl,between,done⟩ := run.terminal
  obtain ⟨left,count⟩ := between.remaining
  refine ⟨pre,last,r,rfl,between,left,by simpa using count,?_⟩
  simp only [output,finish] at done
  split at done
  · contradiction
  · next real =>
    split at done
    · next err =>
      cases done
      exact ⟨⟨real,.inl ⟨err,rfl⟩⟩,rfl⟩
    · next ok =>
      split at done
      · next bad =>
        cases done
        have reason : r.value = 0 ∨ last.left.size < r.value.toNat :=
          bad.imp_left (fun eq => UInt32.toNat_inj.mp eq)
        exact ⟨⟨real,.inr ⟨by simpa using ok,reason,rfl⟩⟩,rfl⟩
      · split at done
        · cases done; contradiction
        · contradiction

-- The host bounds successful counts by the requested length. For a
-- corrupt over-count the interpreter rejects the report, but bytesOut
-- would saturate, so no Linux byte accounting is asserted in that case.
def Bounded (calls : Calls) :=
  ∀ c ∈ calls, c.2.errno = 0 → c.2.value.toNat ≤ c.1.size

theorem gives_up {buf calls out} (run : Runs output ⟨0,buf⟩ calls out)
    (failed : out.errno ≠ 0) (valid : Bounded calls) (prior : Calls) :
    ∃ (pre : Calls) (last : Pending) (r : Reply),
      calls = pre ++ [(last.left,r)] ∧ Between output ⟨0,buf⟩ pre last ∧
      GaveUp last r out ∧ (r.errno ≠ 0 ∨ r.value = 0) ∧
      bytesOut (prior ++ calls) ++ unpack last.left = bytesOut prior ++ unpack buf := by
  obtain ⟨pre,last,r,rfl,part,left,_,err,_⟩ := failed_write run failed
  have bad : r.errno ≠ 0 ∨ r.value = 0 := by
    rcases err.2 with ⟨h,_⟩ | ⟨ok,h,_⟩
    · exact .inl h
    · have bounded := valid (last.left,r) (by simp) ok
      exact .inr (h.resolve_right (Nat.not_lt.mpr bounded))
  refine ⟨pre,last,r,rfl,part,err,bad,?_⟩
  rw [← left]
  rcases bad with fail | zero <;> simp_all [bytesOut,List.append_assoc]

end Tig.Transfer

namespace Tig
open Transfer

def Incomplete (calls : Calls) (payload : Bytes) (out : Reply) :=
  ∀ prior, ∃ (pre : Calls) (last : Pending) (r : Reply),
    calls = pre ++ [(last.left,r)] ∧ Between output ⟨0,pack payload⟩ pre last ∧
    GaveUp last r out ∧ bytesOut (prior ++ calls) ++ unpack last.left =
      bytesOut prior ++ payload

-- Use the very reply that determined the exit status. Empty payloads
-- may finish without issuing a host call.
theorem Delivered.transfer {answer t code}
    (reporting : Delivered answer t code) (actual : ∀ p ∈ t, Script.Realized p.1 p.2) :
    ∃ (fd : UInt32) (payload : Bytes) (out : Reply) (calls : Calls),
      t = [(⟨.write,fd,payload⟩,out)] ∧
      (match answer with
       | .ok data => fd = 1 ∧ payload = data ∧ code = if out.errno == 0 then 0 else 1
       | .error msg => fd = 2 ∧ payload = line (utf8 msg) ∧ code = status msg) ∧
      (calls = [] ∧ payload = [] ∧ out.errno = 0 ∨
       Transfer.Runs output ⟨0,pack payload⟩ calls out) ∧
      (out.errno = 0 → bytesOut calls = payload) ∧
      (out.errno ≠ 0 → Bounded calls → Incomplete calls payload out) := by
  cases reporting with
  | success data out =>
    obtain ⟨calls,run,_,done⟩ := Script.write_stream (actual (⟨.write,1,data⟩,out) (by simp))
    exact ⟨1,data,out,calls,rfl,⟨rfl,rfl,rfl⟩,run,done,account run⟩
  | diagnostic msg out =>
    obtain ⟨calls,run,_,done⟩ := Script.write_stream
      (actual (⟨.write,2,line (utf8 msg)⟩,out) (by simp))
    exact ⟨2,_,out,calls,rfl,⟨rfl,rfl,rfl⟩,run,done,account run⟩
where
  account {calls payload out} (run : calls = [] ∧ payload = [] ∧ out.errno = 0 ∨
      Transfer.Runs output ⟨0,pack payload⟩ calls out)
      (bad : out.errno ≠ 0) (valid : Bounded calls) : Incomplete calls payload out := by
    intro prior
    rcases run with ⟨_,_,ok⟩ | run
    · contradiction
    obtain ⟨pre,last,r,eq,part,err,_,all⟩ := gives_up run bad valid prior
    exact ⟨_,_,_,eq,part,err,by simpa using all⟩

end Tig
