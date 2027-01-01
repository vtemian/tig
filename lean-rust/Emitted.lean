import Received
import Acknowledgements

namespace Tig.Emitted
open Transfer

theorem sent {data pre last} (part : Between output ⟨0,data⟩ pre last) (prior : Calls) :
    bytesOut (prior ++ pre) ++ unpack last.left = bytesOut prior ++ unpack data ∧
    last.count = (bytesOut pre).length := by
  obtain ⟨eq,count⟩ := part.remaining
  have append : bytesOut (prior ++ pre) = bytesOut prior ++ bytesOut pre := List.flatMap_append
  exact ⟨by rw [append,List.append_assoc,eq],by simpa using count⟩

def DeliveredAt (fd : UInt32) (payload : Bytes) (code : UInt32)
    (w : IO.RealWorld) (t : Trace) (result : UInt32) (v : IO.RealWorld) :=
  ∃ r calls, t = [(⟨.write,fd,payload⟩,r)] ∧
    Script.Issued ⟨.write,fd,payload⟩ w calls r v ∧
    ((r.errno = 0 ∧ result = code ∧
       ∀ prior, bytesOut (prior ++ calls) = bytesOut prior ++ payload) ∨
     (r.errno ≠ 0 ∧ result = (if code = 0 then 1 else code) ∧
       (Bounded calls → Incomplete calls payload r)))

theorem emitted {fd data code w t result v}
    (seen : Script.At (emit fd data code) w t (.done result) v) :
    DeliveredAt fd data code w t result v := by
  unfold emit at seen
  cases seen with
  | @next _ _ _ r _ _ _ _ ret tail =>
    cases tail
    obtain ⟨calls,issued⟩ := Script.single_issued ret
    obtain ⟨ok,bad⟩ := Writing.sent _ _ _ _ _ _ issued
    refine ⟨r,calls,rfl,issued,?_⟩
    by_cases good : r.errno = 0
    · exact .inl ⟨good,by simp [good],ok good⟩
    · exact .inr ⟨good,by simp [good],bad good⟩

theorem help {words w t result v} (selected : words ∈ [[],["--help"],["-h"]])
    (seen : Script.At (choose words) w t (.done result) v) :
    DeliveredAt 1 Tig.help 0 w t result v := by
  have eq : choose words = emit 1 Tig.help 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
    rcases selected with rfl | rfl | rfl <;> rfl
  rw [eq] at seen
  exact emitted seen

private def response (r : Reply) : Script UInt32 :=
  if r.errno != 0 then .done 1 else emit 1 (idLine (address r.bytes)) 0

private theorem request : choose ["sha256"] = .ask ⟨.read,0,[]⟩ response := rfl

theorem checksum {w t result v}
    (seen : Script.At (choose ["sha256"]) w t (.done result) v) :
    ∃ r calls mid more, t = (⟨.read,0,[]⟩,r)::more ∧
      Script.Issued ⟨.read,0,[]⟩ w calls r mid ∧
      ((r.errno ≠ 0 ∧ result = 1 ∧ more = [] ∧ mid = v) ∨
       (r.errno = 0 ∧ r.bytes = bytesIn calls ∧
        DeliveredAt 1 (idLine (address (bytesIn calls))) 0 mid more result v)) := by
  rw [request] at seen
  cases seen with
  | next ret tail =>
    obtain ⟨calls,issued⟩ := Script.single_issued ret
    refine ⟨_,calls,_,_,rfl,issued,?_⟩
    unfold response at tail
    split at tail
    · next err => cases tail; exact .inl ⟨by simpa using err,rfl,rfl,rfl⟩
    · next ok =>
      have valid := issued.read_bytes rfl (by simpa using ok)
      rw [valid] at tail
      exact .inr ⟨by simpa using ok,valid,emitted tail⟩

-- The checksum is fixed by the input *before* acknowledging stdout.
-- Even if the write never returns, we know its descriptor and suffix.
theorem pending {w t fd data k v}
    (seen : Script.At (choose ["sha256"]) w t (.ask ⟨.write,fd,data⟩ k) v) :
    ∃ r calls, t = [(⟨.read,0,[]⟩,r)] ∧ Script.Issued ⟨.read,0,[]⟩ w calls r v ∧
      r.errno = 0 ∧ r.bytes = bytesIn calls ∧ fd = 1 ∧
      unpack data = utf8 (address (bytesIn calls)) ++ [10] ∧
      ∀ pre last u, Script.During .write fd output ⟨0,data⟩ v pre last u →
        ∀ prior, bytesOut (prior ++ pre) ++ unpack last.left =
          bytesOut prior ++ idLine (address (bytesIn calls)) := by
  rw [request] at seen
  cases seen with
  | next ret tail =>
    obtain ⟨calls,issued⟩ := Script.single_issued ret
    unfold response at tail
    split at tail
    · cases tail
    · next ok =>
      have valid := issued.read_bytes rfl (by simpa using ok)
      unfold emit at tail
      cases tail with
      | here =>
        refine ⟨_,calls,rfl,issued,by simpa using ok,valid,rfl,?_,?_⟩
        · rw [unpack_pack,valid]; rfl
        · intro pre last u cut prior
          simpa only [unpack_pack,valid] using (sent cut.2 prior).1
      | next _ after => cases after

end Tig.Emitted
