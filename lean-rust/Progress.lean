import Root

namespace Tig.Transfer

-- A finite sequence of replies that still needs a call. It may end
-- after a short transfer or any number of EINTRs. No liveness premise.
inductive Between {α} (m : Machine α) : α → Calls → α → Prop where
  | start {s} : Between m s [] s
  | more {s r next tail last} : m.step s r = .more next → Between m next tail last →
      Between m s ((m.request s,r)::tail) last

theorem Between.finishWith {α m} {s last : α} {pre rest result}
    (progress : Between m s pre last) (finish : Runs m last rest result) :
    Runs m s (pre ++ rest) result := by
  induction progress with
  | start => exact finish
  | more step _ ih => exact .more step (ih finish)

theorem Runs.beforeCall {α m} {s : α} {pre buf r rest result}
    (run : Runs m s (pre ++ (buf,r)::rest) result) :
    ∃ current, Between m s pre current ∧ buf = m.request current ∧
      Runs m current ((buf,r)::rest) result := by
  induction pre generalizing s with
  | nil =>
    cases run with
    | stop step => exact ⟨_,.start,rfl,.stop step⟩
    | more step tail => exact ⟨_,.start,rfl,.more step tail⟩
  | cons p pre ih =>
    rw [List.cons_append] at run
    generalize h : pre ++ (buf,r)::rest = calls at run
    cases run with
    | stop => simp at h
    | more step tail =>
      subst calls
      obtain ⟨current,before,eq,after⟩ := ih tail
      exact ⟨_,.more step before,eq,after⟩

-- Appending an EOF is a proof device for inspecting the accumulator. The
-- prefix itself can be part of a failed read, or never resume at all.
theorem Between.buffered {acc pre last} (progress : Between input acc pre last) :
    unpack last = unpack acc ++ bytesIn pre := by
  let eof : Reply := ⟨0,0,ByteArray.empty⟩
  have stop : Runs input last [(input.request last,eof)] ⟨0,0,last⟩ := .stop rfl
  have h := received (progress.finishWith stop) rfl
  simpa [bytesIn,eof,Reply.bytes,unpack,ByteArray.empty,ByteArray.emptyWithCapacity] using h

-- Bytes already accepted followed by the exact next Linux buffer recover
-- the original request, with no gaps or duplicate data.
theorem Between.remaining {s pre last} (progress : Between output s pre last) :
    bytesOut pre ++ unpack last.left = unpack s.left ∧
    last.count = s.count + (bytesOut pre).length := by
  induction progress with
  | start => simp [bytesOut]
  | @more a r b tail last step _ ih =>
    simp only [output,finish] at step
    split at step
    · next interrupted =>
      cases step
      simpa [bytesOut,interrupted] using ih
    split at step
    · contradiction
    · next good =>
      split at step
      · contradiction
      · next valid =>
        split at step
        · contradiction
        cases step
        have left (buf : ByteArray) (n : Nat) :
            unpack (buf.extract n buf.size) = (unpack buf).drop n := by
          cases buf
          simp [unpack,ByteArray.extract,ByteArray.copySlice,ByteArray.empty,
            ByteArray.emptyWithCapacity,ByteArray.size]
          exact List.take_of_length_le (by simp)
        have wrote : bytesOut ((output.request a,r)::tail) =
            (unpack a.left).take r.value.toNat ++ bytesOut tail := by
          simp [output,bytesOut,(by simpa using good : r.errno = 0)]
        simp only [left] at ih
        rw [wrote,List.append_assoc,ih.1,List.take_append_drop,List.length_append,
          List.length_take,Packed.length,Nat.min_eq_left (by omega)]
        exact ⟨rfl,ih.2.trans (Nat.add_assoc _ _ _)⟩

end Tig.Transfer

namespace Tig
open Transfer

theorem Exited.input_progress {t code fd request r} (exit : Exited t code)
    (read : (⟨Op.read,fd,request⟩,r) ∈ t) :
    ∃ calls, Transfer.Runs input ByteArray.empty calls r ∧
      (r.errno = 0 → r.bytes = bytesIn calls) ∧
      ∀ pre buf reply rest, calls = pre ++ (buf,reply)::rest →
        ∃ acc, Between input ByteArray.empty pre acc ∧ unpack acc = bytesIn pre ∧
          buf = ByteArray.empty := by
  have actual := exit.2.2.2.1 _ read
  change ∃ c, Transfer.Runs input ByteArray.empty c r at actual
  obtain ⟨calls,run⟩ := actual
  refine ⟨calls,run,fun ok => received run ok,?_⟩
  rintro pre buf reply rest rfl
  obtain ⟨acc,p,eq,_⟩ := run.beforeCall
  exact ⟨acc,p,p.buffered,eq⟩

theorem Exited.output_progress {t code fd r} {bytes : Bytes} (exit : Exited t code)
    (write : (⟨Op.write,fd,bytes⟩,r) ∈ t) :
    ∃ calls, (calls = [] ∧ bytes = [] ∧ r.errno = 0 ∨
        Transfer.Runs output ⟨0,pack bytes⟩ calls r) ∧
      bytesOut calls <+: bytes ∧ (r.errno = 0 → bytesOut calls = bytes) ∧
      ∀ pre buf reply rest, calls = pre ++ (buf,reply)::rest →
        bytesOut pre ++ unpack buf = bytes ∧
        Between output ⟨0,pack bytes⟩ pre ⟨(bytesOut pre).length,buf⟩ := by
  obtain ⟨calls,run,written,success⟩ := Script.write_stream (exit.2.2.2.1 _ write)
  refine ⟨calls,run,written,success,?_⟩
  rintro pre buf reply rest rfl
  rcases run with ⟨empty,_⟩ | run
  · simp at empty
  obtain ⟨⟨count,left⟩,p,rfl,_⟩ := run.beforeCall
  obtain ⟨eq,size⟩ := p.remaining
  simp only [unpack_pack,Nat.zero_add] at eq size
  subst count
  exact ⟨eq,p⟩

end Tig
