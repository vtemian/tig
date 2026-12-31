import Reopen

namespace Tig.Probe

-- File semantics required of the host while the directory is locked. The
-- read and close calls belong to that open descriptor. A wrong errno or
-- failed close is not evidence that the file is absent.
inductive Reads (dir : UInt32) (files : Files) : Trace → Prop where
  | nil : Reads dir files []
  | absent {key f tail} : files key = none → Reply.errno f = 2 →
    Reads dir files tail → Reads dir files ((⟨.file,dir,utf8 key⟩,f)::tail)
  | present {key f} {data closed : Reply} {tail} : files key = some data.bytes → Reply.errno f = 0 →
    data.errno = 0 → Reply.errno closed = 0 → Reads dir files tail →
    Reads dir files ((⟨.file,dir,utf8 key⟩,f)::(⟨.read,f.value,[]⟩,data)::
      (⟨.close,f.value,[]⟩,closed)::tail)

-- Avoid assuming injectivity of an opaque host encoding. Only keys used
-- in accepted opens need the UTF-8 round trip.
def Names (files : Files) :=
  ∀ a b, utf8 a = utf8 b → files a = files b

theorem reads_refine {α} (plan : Probe α) {dir t result files}
    (names : Names files)
    (h : Script.Runs (run dir plan) t result) (io : Reads dir files t) :
    inspect files plan = result := by
  induction plan generalizing t with
  | done | fail => cases h; rfl
  | read key next ih =>
    rw [run] at h
    simp only [Bind.bind, Script.thenDo, Script.call, Pure.pure] at h
    cases h with
    | ask h =>
      rw [inspect]
      generalize eq : utf8 key = name at io
      cases io with
      | absent absent enoent tail =>
        rw [names _ _ eq, absent]
        simp [enoent] at h
        exact ih _ h tail
      | present disk opened read closed tail =>
        rw [names _ _ eq, disk,Reply.bytes,Option.map_some,pack_unpack]
        simp [opened] at h
        cases h with
        | ask h =>
          cases h with
          | ask h =>
            simp [read,closed] at h
            exact ih _ h tail

theorem absent_only {dir key t}
    (h : Script.Runs (run dir (get key)) t (.ok none)) :
    ∃ r, t = [(⟨.file,dir,utf8 key⟩,r)] ∧ r.errno = 2 := by
  simp only [get,run,Bind.bind,Script.call,Script.thenDo,Pure.pure] at h
  cases h with
  | ask h =>
    dsimp only at h
    split at h
    · next yes => cases h; exact ⟨_,rfl,eq_of_beq yes⟩
    · split at h
      · cases h
      · cases h with
        | ask h =>
          cases h with
          | ask h =>
            dsimp only at h
            split at h <;> cases h

theorem real_replay {dir t v files} (names : Names files)
    (h : Script.Runs (run dir openView) t (.ok v)) (io : Reads dir files t) :
    files "journal" = some (encodeLog (v.rows.map Prod.fst)) ∧ v.rows ≠ [] ∧
      Grounded files v.rows ∧ Immutable v.log := by
  obtain ⟨journal,present,good⟩ := opened (reads_refine _ names h io)
  exact ⟨journal,present,good,grounded_immutable good⟩

end Tig.Probe
