import Guard
import Audit

namespace Tig

-- Host write_all may fail after exposing a prefix. A failed diagnostic
-- preserves the original classification, including 3.
inductive Delivered : Result Bytes → Trace → UInt32 → Prop where
  | success (bytes : Bytes) (r : Reply) :
      Delivered (.ok bytes) [(⟨.write,1,bytes⟩,r)] (if r.errno == 0 then 0 else 1)
  | diagnostic (msg : String) (r : Reply) :
      Delivered (.error msg) [(⟨.write,2,line (utf8 msg)⟩,r)] (status msg)

theorem sent {answer t code} (run : Script.Runs (report answer) t code) :
    Delivered answer t code := by
  cases answer with
  | ok bytes =>
    obtain ⟨r,rfl,rfl⟩ := lost_output run
    exact .success _ _
  | error msg =>
    have e := diagnostic run
    obtain ⟨r,rfl,_⟩ := delivery run
    rw [e]
    exact .diagnostic _ _

inductive Outcome (words : List String) : Trace → UInt32 → Prop where
  | help {t code} : words ∈ [[],["--help"],["-h"]] →
    Delivered (.ok Tig.help) t code → Outcome words t code
  | codec : words = ["check-codec"] → Outcome words [] (if codecCheck.isOk then 0 else 1)
  | input {r} : words = ["sha256"] → Reply.errno r ≠ 0 →
    Outcome words [(⟨.read,0,[]⟩,r)] 1
  | checksum {r t code} : words = ["sha256"] → Reply.errno r = 0 →
    Delivered (.ok (idLine (address r.bytes))) t code →
    Outcome words ((⟨.read,0,[]⟩,r)::t) code
  | command {path cmd before out answer code} :
    (words = "-d"::path::cmd ∨ words = "--database"::path::cmd ∨
      (path = "tig.db" ∧ words = cmd)) →
    Script.Runs (dispatch path cmd) before answer → Delivered answer out code →
    Outcome words (before ++ out) code

theorem command_exit {words path cmd t code}
    (shape : words = "-d"::path::cmd ∨ words = "--database"::path::cmd ∨
      (path = "tig.db" ∧ words = cmd))
    (h : Script.Runs (dispatch path cmd >>= report) t code) :
    Outcome words t code := by
  obtain ⟨a,b,c,rfl,store,out⟩ := Script.bind_runs _ _ h
  exact .command shape store (sent out)

theorem outcome {words t code} (h : Script.Runs (choose words) t code) :
    Outcome words t code := by
  unfold choose at h
  split at h
  · exact .help (by simp) (sent h)
  · exact .help (by simp) (sent h)
  · exact .help (by simp) (sent h)
  · cases h; exact .codec rfl
  · obtain ⟨r,b,c,rfl,input,out⟩ := Script.bind_runs _ _ h
    rw [Script.call_runs input]
    dsimp only at out
    split at out
    · next bad =>
      cases out
      exact .input rfl (by simpa using bad)
    · next ok => exact .checksum rfl (by simpa using ok) (sent out)
  · exact command_exit (.inl rfl) h
  · exact command_exit (.inr (.inl rfl)) h
  · exact command_exit (.inr (.inr ⟨rfl,rfl⟩)) h

-- Include the executable name in the UTF-8 test, but never in dispatch.
inductive Invocation : UInt32 → List String → Nat → Trace → UInt32 → Prop where
  | limit {i acc} : Invocation i acc 0 [] 2
  | stop {i acc n t code r} : Reply.errno r = 2 → Outcome acc.reverse.tail t code →
    Invocation i acc (n+1) ((⟨.arg,i,[]⟩,r)::t) code
  | failed {i acc n r} : Reply.errno r ≠ 2 → r.errno ≠ 0 →
    Invocation i acc (n+1) [(⟨.arg,i,[]⟩,r)] 2
  | encoding {i acc n r} : Reply.errno r = 0 → string? r.bytes = none →
    Invocation i acc (n+1) [(⟨.arg,i,[]⟩,r)] 2
  | arg {i acc n t code r s} : Reply.errno r = 0 → string? r.bytes = some s →
    Invocation (i+1) (s::acc) n t code → Invocation i acc (n+1) ((⟨.arg,i,[]⟩,r)::t) code

theorem invocation {i acc n t code} (run : Script.Runs (arguments i acc n) t code) :
    Invocation i acc n t code := by
  induction n generalizing i acc t with
  | zero => cases run; exact .limit
  | succ n ih =>
    rw [arguments] at run
    cases run with
    | ask h =>
      dsimp only at h
      split at h
      · next endArgs => exact .stop (eq_of_beq endArgs) (outcome h)
      · next more =>
        split at h
        · next bad =>
          cases h
          exact .failed (by simpa using more) (by simpa using bad)
        · next ok =>
          split at h
          · next decode => cases h; exact .encoding (by simpa using ok) decode
          · next decode => exact .arg (by simpa using ok) decode (ih h)

theorem entry {t code} (run : Script.Runs program t code) :
    Invocation 0 [] (2^32) t code ∧ (code = 3 → NoInstall t) :=
  ⟨invocation run,fun eq => conflict_exit (eq ▸ run)⟩

-- Invert the actual directory and reporting calls. This preserves the
-- original storage outcome even if delivery was short or failed.
theorem after_close {dir create plan t code}
    (h : Script.Runs (withDirectory dir create plan >>= report) t code) :
    ∃ before closed out answer, Script.Runs (locked dir create plan) before answer ∧
      Delivered answer out code ∧ t = (before ++ [(⟨.close,dir,[]⟩,closed)]) ++ out := by
  obtain ⟨answer,store,out,rfl,db,reply⟩ := Script.bind_runs _ _ h
  obtain ⟨before,closed,first,eq⟩ := released db
  exact ⟨_,_,_,_,first,sent reply,by rw [eq]⟩

theorem transact_ok {dir plan t bytes} (h : Script.Runs (transact dir plan) t (.ok bytes)) :
    ∃ before rest action, t = before ++ rest ∧ Probe.ReadOnly before ∧
      Script.Runs (plan.run dir) before (.ok action) ∧
      ((action = .answer bytes ∧ rest = []) ∨
       ∃ p fd, action = .publish p ∧ bytes = idLine p.row.next ∧
        Step.Completed dir 0 (Step.program p.batch p.bytes) rest fd) := by
  obtain ⟨x,a,b,eq,read,last⟩ := Script.bind_runs _ _ h
  cases x with
  | error => cases last
  | ok action =>
    refine ⟨a,b,action,eq,Probe.readonly _ _ read,read,?_⟩
    cases action with
    | answer => cases last; exact .inl ⟨rfl,rfl⟩
    | publish p =>
      obtain ⟨out,fd,done⟩ := receipt_trace last
      exact .inr ⟨p,fd,rfl,out,done⟩

theorem broken_stdout {p dir t bytes out code}
    (win : Script.Runs (finish dir (.ok (.publish p))) t (.ok bytes))
    (reporting : Delivered (.ok bytes) out code) (bad : code ≠ 0) :
    code = 1 ∧ bytes = idLine p.row.next ∧
      (∃ r, out = [(⟨.write,1,bytes⟩,r)] ∧ r.errno ≠ 0) ∧
      ∃ fd, Step.Completed dir 0 (Step.program p.batch p.bytes) t fd := by
  obtain ⟨key,done⟩ := receipt_trace win
  cases reporting with
  | success _ r =>
    by_cases ok : r.errno = 0
    · simp [ok] at bad
    · exact ⟨by simp [ok],key,⟨r,rfl,ok⟩,done⟩

end Tig
