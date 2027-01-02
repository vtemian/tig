import Acknowledgements

namespace Tig.Step

theorem Completed.join {dir tmp left right t mid u last}
    (first : Completed dir tmp left t mid) (second : Completed dir mid right u last) :
    Completed dir tmp (left ++ right) (t ++ u) last := by
  induction first with
  | nil => exact second
  | cons ok _ ih => exact .cons ok (ih second)

namespace Replacement

variable {dir tmp fd last : UInt32} {data : Bytes} {leaf : String} {t : Trace}

-- This segment starts with an open temporary descriptor. Both error
-- exits include the abort close even if the close itself fails.
theorem flush {answer}
    (run : Script.Runs (play dir fd [.write (pack data),.flush]) t answer) :
    ∃ (out : Reply) (rest : Trace), t = (⟨.write,fd,data⟩,out)::rest ∧
      Writing.Sent fd data out ∧
      ((out.errno ≠ 0 ∧ answer = .error "short write" ∧
        ∃ closed, rest = [(⟨.close,fd,[]⟩,closed)]) ∨
       (out.errno = 0 ∧ ∃ sync endOps, rest = (⟨.sync,fd,[]⟩,sync)::endOps ∧
         ((sync.errno ≠ 0 ∧ answer = .error "file sync failed" ∧
           ∃ closed, endOps = [(⟨.close,fd,[]⟩,closed)]) ∨
          (sync.errno = 0 ∧ answer = .ok () ∧ endOps = [])))) := by
  rw [play] at run
  cases run with
  | @ask _ _ out rest _ after =>
    refine ⟨out,rest,rfl,Writing.sent _ _ _,?_⟩
    simp only [ok,advance,beq_iff_eq] at after
    split at after
    · next wrote =>
      rw [play] at after
      cases after with
      | @ask _ _ sync endOps _ syncRun =>
        refine .inr ⟨wrote,sync,endOps,rfl,?_⟩
        simp only [ok,advance,beq_iff_eq] at syncRun
        split at syncRun
        · next synced =>
          rw [play] at syncRun
          cases syncRun
          exact .inr ⟨synced,rfl,rfl⟩
        · next failed =>
          cases syncRun with
          | ask cleanup => cases cleanup; exact .inl ⟨failed,rfl,_,rfl⟩
    · next failed =>
      cases after with
      | ask cleanup => cases cleanup; exact .inl ⟨failed,rfl,_,rfl⟩

def Ready (dir : UInt32) (data : Bytes) (t : Trace) (fd : UInt32) :=
  ∃ created out sync closed,
    t = [(⟨.create,dir,utf8 "pending"⟩,created),(⟨.write,fd,data⟩,out),
      (⟨.sync,fd,[]⟩,sync),(⟨.close,fd,[]⟩,closed)] ∧
    created.errno = 0 ∧ created.value = fd ∧ out.errno = 0 ∧
    Writing.Sent fd data out ∧ sync.errno = 0 ∧ closed.errno = 0

def Staged (dir : UInt32) (data : Bytes) (t : Trace) (fd : UInt32) :=
  ∃ removed rest, t = (⟨.unlink,dir,utf8 "pending"⟩,removed)::rest ∧
    (removed.errno = 0 ∨ removed.errno = 2) ∧ Ready dir data rest fd

def Installed (dir : UInt32) (leaf : String) (data : Bytes) (t : Trace) (fd : UInt32) :=
  ∃ before renamed, t = before ++ [(⟨.rename,dir,utf8 leaf⟩,renamed)] ∧
    Staged dir data before fd ∧ renamed.errno = 0

theorem ready (done : Completed dir tmp [.create,.write (pack data),.flush,.close] t fd) :
    Ready dir data t fd := by
  cases done with
  | cons created rest =>
    cases rest with
    | cons wrote rest =>
      cases rest with
      | cons synced rest =>
        cases rest with
        | cons closed rest =>
          cases rest
          exact ⟨_,_,_,_,rfl,eq_of_beq created,rfl,eq_of_beq wrote,
            Writing.sent _ _ _,eq_of_beq synced,eq_of_beq closed⟩

theorem staged
    (done : Completed dir tmp [.cleanup,.create,.write (pack data),.flush,.close] t fd) :
    Staged dir data t fd := by
  cases done with
  | cons cleared rest =>
    exact ⟨_,_,rfl,by simpa [ok] using cleared,ready rest⟩

theorem installed (done : Completed dir tmp (replace leaf data) t last) :
    Installed dir leaf data t last := by
  obtain ⟨before,_,_,rfl,staging,rename⟩ := cut
    (left := [.cleanup,.create,.write (pack data),.flush,.close]) (right := [.rename leaf]) done
  cases rename with
  | cons renamed rest =>
    cases rest
    exact ⟨before,_,rfl,staged staging,eq_of_beq renamed⟩

end Replacement
end Tig.Step
