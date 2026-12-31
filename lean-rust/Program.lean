import Cause

namespace Tig

-- Record each successful argv reply and the terminating sentinel.
-- The executable name is checked and then dropped exactly once.
inductive Startup : UInt32 → List String → Nat → Trace → List String → Prop where
  | stop {i acc n r} : Reply.errno r = 2 →
    Startup i acc (n+1) [(⟨.arg,i,[]⟩,r)] acc.reverse.tail
  | arg {i acc n r s more words} : Reply.errno r = 0 → string? r.bytes = some s →
    Startup (i+1) (s::acc) n more words →
    Startup i acc (n+1) ((⟨.arg,i,[]⟩,r)::more) words

theorem Startup.safe {i acc n t words} (h : Startup i acc n t words) : NoInstall t := by
  induction h with
  | stop => simp [NoInstall]
  | arg _ _ _ ih => exact no_install_append (a := [_]) (by simp [NoInstall]) ih

theorem startup {i acc n t code} (run : Script.Runs (arguments i acc n) t code) :
    (code = 2 ∧ NoInstall t) ∨ ∃ argv words body, t = argv ++ body ∧
      Startup i acc n argv words ∧ Script.Runs (choose words) body code := by
  induction n generalizing i acc t with
  | zero => cases run; exact .inl ⟨rfl,by simp [NoInstall]⟩
  | succ n ih =>
    rw [arguments] at run
    cases run with
    | @ask _ _ r tail _ h =>
      dsimp only at h
      split at h
      · next endArgs => exact .inr ⟨_,_,_,rfl,.stop (eq_of_beq endArgs),h⟩
      · next _ =>
        split at h
        · cases h; exact .inl ⟨rfl,by simp [NoInstall]⟩
        · next ok =>
          split at h
          · cases h; exact .inl ⟨rfl,by simp [NoInstall]⟩
          · next decode =>
            rcases ih h with ⟨eq,safe⟩ | ⟨argv,words,body,rfl,initial,cmd⟩
            · exact .inl ⟨eq,no_install_append (a := [(⟨.arg,i,[]⟩,r)]) (by simp [NoInstall]) safe⟩
            · exact .inr ⟨_,_,_,rfl,.arg (by simpa using ok) decode initial,cmd⟩

abbrev ExitCode (code : UInt32) := code = 0 ∨ code = 1 ∨ code = 2 ∨ code = 3

theorem Delivered.codes {answer out code} (sent : Delivered answer out code) :
    ExitCode code := by
  cases sent with
  | success => split <;> decide
  | diagnostic => unfold status; split <;> first | decide | split <;> decide

theorem program_codes {t code} (run : Script.Runs program t code) : ExitCode code := by
  rcases startup run with ⟨rfl,_⟩ | ⟨_,_,_,_,_,cmd⟩
  · decide
  cases outcome cmd with
  | help _ sent | checksum _ _ sent | command _ _ sent => exact sent.codes
  | codec => split <;> decide
  | input => decide

theorem conflict_route {words t} (run : Script.Runs (choose words) t 3) :
    ∃ path, ∃ c : Command, route words = some (path,c.words) := by
  have shape := outcome run
  generalize eq : (3 : UInt32) = code at shape
  cases shape with
  | help _ sent | checksum _ _ sent =>
    subst code
    have impossible := sent.three.1
    contradiction
  | input => contradiction
  | codec => split at eq <;> contradiction
  | @command path cmd before out answer code which store sent =>
    subst code
    rcases Command.complete path cmd with ⟨c,rfl⟩ | usage
    · exact ⟨path,c,which⟩
    · rw [usage] at store
      cases store
      exact False.elim ((by decide : "usage" ≠ "conflict") (Except.error.inj sent.three.1))

-- No premises about argv, the selected operation, stderr or a healthy
-- store. The cause inside ConflictTrace is conditional on the host's
-- file names and attempted reads on the selected planner subtrace.
theorem program_conflict {t} (run : Script.Runs program t 3) :
    NoInstall t ∧ ∃ argv words body path, ∃ c : Command, t = argv ++ body ∧
      Startup 0 [] (2^32) argv words ∧ route words = some (path,c.words) ∧
      Script.Runs (choose words) body 3 ∧ ConflictTrace c path body := by
  refine ⟨conflict_exit run,?_⟩
  rcases startup run with ⟨bad,_⟩ | ⟨argv,words,body,rfl,start,cmd⟩
  · contradiction
  obtain ⟨path,c,which⟩ := conflict_route cmd
  exact ⟨_,_,_,_,_,rfl,start,which,cmd,Command.conflict_cause which cmd⟩

theorem repository_or_quiet {words t code} (run : Script.Runs (choose words) t code) :
    NoInstall t ∨ ∃ path, ∃ c : Command, route words = some (path,c.words) := by
  cases outcome run with
  | help _ sent => exact .inl sent.safe
  | checksum _ _ sent => exact .inl (no_install_append (a := [_]) (by simp [NoInstall]) sent.safe)
  | input | codec => exact .inl (by simp [NoInstall])
  | @command path cmd before out answer code which store sent =>
    rcases Command.complete path cmd with ⟨c,rfl⟩ | usage
    · exact .inr ⟨path,c,which⟩
    · rw [usage] at store
      cases store
      exact .inl sent.safe

-- Any interrupted program with a publication operation contains a full
-- validated argv and a cut of that same command. No normal exit required.
theorem program_cut {t} (cut : Script.Partial program t) :
    NoInstall t ∨ ∃ argv words body path, ∃ c : Command, t = argv ++ body ∧
      Startup 0 [] (2^32) argv words ∧ route words = some (path,c.words) ∧
      Script.Partial (choose words) body ∧ CommandCut c path body := by
  obtain ⟨suffix,code,run⟩ := cut.extension
  rcases startup run with ⟨_,safe⟩ | ⟨argv,words,body,eq,start,cmd⟩
  · exact .inl (safe.front ⟨_,rfl⟩)
  have pre : t <+: argv ++ body := ⟨suffix,eq⟩
  rcases repository_or_quiet cmd with quiet | ⟨path,c,which⟩
  · exact .inl ((no_install_append start.safe quiet).front pre)
  rcases split_front pre with early | ⟨part,rfl,h⟩
  · exact .inl (start.safe.front early)
  · exact .inr ⟨_,_,_,_,_,rfl,start,which,cmd.front h,Command.interrupted which (cmd.front h)⟩

end Tig
