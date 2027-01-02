import CliConflict
import DispatchIO

namespace Tig.Termination
open Transfer

variable {args : List String} {w mid v : IO.RealWorld} {t pre out : Trace}
  {exit : UInt32} {payload : Bytes} {calls : Calls} {r : Reply}

def ReadFailure (calls : Calls) (r : Reply) :=
  ∀ prior, ∃ pre acc last, calls = pre ++ [(ByteArray.empty,last)] ∧
    Between input ByteArray.empty pre acc ∧ bytesIn (prior ++ calls) = bytesIn prior ++ unpack acc ∧
    last.errno ≠ 4 ∧ last.errno ≠ 0 ∧ r = ⟨last.errno,0,ByteArray.empty⟩

def WriteFailure (payload : Bytes) (calls : Calls) (r : Reply) :=
  (∃ pre last reply, calls = pre ++ [(last.left,reply)] ∧
    Between output ⟨0,pack payload⟩ pre last ∧ bytesOut pre ++ unpack last.left = payload ∧
    GaveUp last reply r) ∧ (Bounded calls → Incomplete calls payload r)

theorem read_failure (issued : Script.Issued ⟨.read,0,[]⟩ w calls r v)
    (bad : r.errno ≠ 0) : ReadFailure calls r := by
  cases issued with
  | read _ _ run =>
    intro prior
    obtain ⟨_,_,_,eq,part,bytes,terminal,last⟩ := consumed run prior
    rcases last with ⟨_,_,rfl⟩ | last
    · exact False.elim (bad rfl)
    · exact ⟨_,_,_,eq,part,bytes,terminal,last⟩
  | _ => contradiction

theorem write_failure (issued : Script.Issued ⟨.write,1,payload⟩ w calls r v)
    (bad : r.errno ≠ 0) (account : Bounded calls → Incomplete calls payload r) :
    WriteFailure payload calls r := by
  refine ⟨?_,account⟩
  cases issued with
  | write _ _ _ run =>
    obtain ⟨_,_,_,eq,part,left,_,err,_⟩ := failed_write run bad
    exact ⟨_,_,_,eq,part,by simpa [Request.raw] using left,err⟩
  | empty => exact False.elim (bad rfl)
  | _ => contradiction

-- A status-one write failure preserves a precise prefix, without
-- claiming anything about whether an earlier transaction committed.
inductive Classified (args : List String) (w v : IO.RealWorld) : Trace → UInt32 → Prop where
  | codec : args = ["check-codec"] → Classified args w v [] 0
  | success {pre out mid payload} : Emitted.DeliveredAt 1 payload 0 mid out 0 v →
      Classified args w v (pre ++ out) 0
  | input {calls r} : args = ["sha256"] → Script.Issued ⟨.read,0,[]⟩ w calls r v →
      ReadFailure calls r → Classified args w v [(⟨.read,0,[]⟩,r)] 1
  | diagnostic {pre out mid e} : Tig.status e = 1 →
      Emitted.DeliveredAt 2 (line (utf8 e)) 1 mid out 1 v → Classified args w v (pre ++ out) 1
  | lost {pre mid calls r} {payload : Bytes} : Script.Issued ⟨.write,1,payload⟩ mid calls r v → r.errno ≠ 0 →
      WriteFailure payload calls r → Classified args w v (pre ++ [(⟨.write,1,payload⟩,r)]) 1
  | syntax {path cmd t} : route args = some (path,cmd) → (¬ ∃ c : Command, c.words = cmd) →
      Emitted.DeliveredAt 2 (line (utf8 "usage")) 2 w t 2 v → Classified args w v t 2
  | conflict {path c pre out mid} : route args = some (path,Command.words c) →
      Preflight.Conflict c path pre → NoInstall pre →
      Emitted.DeliveredAt 2 (line (utf8 "conflict")) 3 mid out 3 v → Classified args w v (pre ++ out) 3

theorem stdout (delivery : Emitted.DeliveredAt 1 payload 0 mid out exit v) :
    Classified args w v (pre ++ out) exit := by
  obtain ⟨r,calls,rfl,issued,ok⟩ := delivery
  rcases ok with ⟨good,rfl,all⟩ | ⟨bad,eq,account⟩
  · exact .success ⟨r,calls,rfl,issued,.inl ⟨good,rfl,all⟩⟩
  · have one : exit = 1 := eq
    rw [one]
    exact .lost issued bad (write_failure issued bad account)

theorem checksum (seen : Script.At (choose ["sha256"]) w t (.done exit) v) :
    Classified ["sha256"] w v t exit := by
  obtain ⟨r,calls,_,_,rfl,issued,result⟩ := Emitted.checksum seen
  rcases result with ⟨bad,rfl,rfl,rfl⟩ | ⟨_,_,sent⟩
  · exact .input rfl issued (read_failure issued bad)
  · exact stdout (pre := [(⟨.read,0,[]⟩,r)]) sent

theorem repository {path cmd} (which : route args = some (path,cmd))
    (seen : Script.At (choose args) w t (.done exit) v) : Classified args w v t exit := by
  by_cases known : ∃ c : Command, c.words = cmd
  · obtain ⟨c,rfl⟩ := known
    obtain ⟨answer,_,_,_,rfl,ran,db,sent,reply⟩ := DispatchIO.ready which seen
    cases answer with
    | ok bytes => exact stdout (payload := bytes) reply
    | error e =>
      have code := sent.error.1
      by_cases ordinary : Tig.status e = 1
      · have one := code.trans ordinary
        rw [one] at reply ⊢
        simp only [DispatchIO.Reported,ordinary] at reply
        exact .diagnostic ordinary reply
      · have nz : Tig.status e ≠ 0 := by unfold Tig.status; split <;> first | decide | split <;> decide
        obtain ⟨why,eq,three,_⟩ := Preflight.special_execution db sent
          ⟨fun h => nz (code.symm.trans h),fun h => ordinary (code.symm.trans h)⟩
        cases eq
        rw [three] at reply ⊢
        exact .conflict which why (dispatch_safe ran.finished) reply
  · have two := (invalid_command which known seen.finished).1
    subst exit
    rw [routed which,(Command.complete path cmd).resolve_left known] at seen
    exact .syntax which known (Emitted.emitted seen)

theorem cli_outcome (seen : Script.At (choose args) w t (.done exit) v) :
    Classified args w v t exit := by
  cases outcome seen.finished with
  | help selected _ => exact stdout (pre := []) (Emitted.help selected seen)
  | codec eq => subst args; rw [codec_ok]; exact .codec rfl
  | input eq _ => subst args; exact checksum seen
  | checksum eq _ _ => subst args; exact checksum seen
  | command which _ _ => exact repository which seen

end Tig.Termination
