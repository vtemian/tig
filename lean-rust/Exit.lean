import Main
import Reservation

namespace Tig

def NoInstall (trace : Trace) : Prop :=
  ∀ item ∈ trace, item.1.op ∉ [Op.rename,Op.create,Op.unlink]

def SafeExit {α} (p : Script α) (x : α) : Prop :=
  ∀ {t}, Script.Runs p t x → NoInstall t

theorem no_install_append {a b} (ha : NoInstall a) (hb : NoInstall b) :
    NoInstall (a ++ b) := by
  intro item mem
  exact (List.mem_append.mp mem).elim (ha _) (hb _)

theorem safe_done {α} {a x : α} : SafeExit (.done a) x := by
  intro t h
  cases h
  simp [NoInstall]

theorem safe_call {α} {op fd data} {k : Reply → Script α} {x}
    (allowed : op ∉ [Op.rename,Op.create,Op.unlink]) (next : ∀ r, SafeExit (k r) x) :
    SafeExit (Script.call op fd data >>= k) x := by
  intro t h
  obtain ⟨r,a,b,eq,call,tail⟩ := Script.bind_runs _ _ h
  rw [eq,Script.call_runs call]
  exact no_install_append (by simpa [NoInstall] using allowed) (next r tail)

theorem transaction_safe {dir plan} :
    SafeExit (transact dir plan) (.error "conflict") := by
  intro t h item mem
  have good := no_install h item mem
  simp at good ⊢
  grind

theorem pure_step {α β} (a : α) (f : α → Script β) : (pure a >>= f) = f a := rfl

theorem locked_safe {dir create plan} :
    SafeExit (locked dir create plan) (.error "conflict") := by
  cases create <;> simp only [locked,Bool.false_eq_true,↓reduceIte,pure_step] <;>
    apply safe_call (by simp) <;> intro r <;> split
  · exact safe_done
  · exact transaction_safe
  · exact safe_done
  · intro t h
    obtain ⟨ok,a,b,eq,first,last⟩ := Script.bind_runs _ _ h
    rw [eq]
    apply no_install_append
    · revert first
      suffices safe : SafeExit (syncParent dir) ok by exact fun h => safe h
      simp only [syncParent,pure_step]
      apply safe_call (by simp)
      intro parent
      split
      · exact safe_done
      · apply safe_call (by simp)
        intro synced
        apply safe_call (by simp)
        exact fun _ => safe_done
    · cases ok
      · exact safe_done last
      · exact transaction_safe last

theorem directory_safe {dir create plan} :
    SafeExit (withDirectory dir create plan) (.error "conflict") := by
  intro t h
  obtain ⟨before,r,locked,eq⟩ := released h
  rw [eq]
  exact no_install_append (locked_safe locked) (by simp [NoInstall])

theorem repository_safe {path create plan} :
    SafeExit (repository path create plan) (.error "conflict") := by
  cases create <;> simp only [repository,Bool.false_eq_true,↓reduceIte,pure_step] <;> split
  · exact safe_done
  · apply safe_call (by simp)
    intro dir
    split
    · exact safe_done
    · split
      · exact safe_done
      · exact directory_safe
  · exact safe_done
  · apply safe_call (by simp)
    intro made
    split
    · exact safe_done
    · apply safe_call (by simp)
      intro dir
      split
      · exact safe_done
      · split
        · exact safe_done
        · exact directory_safe

theorem dispatch_safe {path words} :
    SafeExit (dispatch path words) (.error "conflict") := by
  simp only [dispatch]
  split <;> first | exact repository_safe | exact safe_done | skip
  all_goals
    apply safe_call (by simp)
    intro r
    split
    · exact safe_done
    · exact repository_safe

theorem reported {path words} :
    SafeExit (dispatch path words >>= report) 3 := by
  intro t h
  obtain ⟨answer,a,b,eq,store,reply⟩ := Script.bind_runs _ _ h
  rw [eq]
  cases answer with
  | ok bytes =>
    obtain ⟨r,_,bad⟩ := lost_output reply
    split at bad <;> contradiction
  | error msg =>
    have code := diagnostic reply
    have conflict : msg = "conflict" := by
      unfold status at code
      split at code
      · contradiction
      · split at code
        · next h => exact eq_of_beq h
        · contradiction
    subst msg
    obtain ⟨r,trace,_⟩ := delivery reply
    rw [trace]
    exact no_install_append (dispatch_safe store) (by simp [NoInstall])

theorem safe_emit {fd data code} : SafeExit (emit fd data code) 3 := by
  intro t h
  obtain ⟨r,eq,_⟩ := delivery h
  simp [eq,NoInstall]

theorem safe_words (words : List String) : SafeExit (choose words) 3 := by
  unfold choose
  split <;> first | exact safe_emit | exact safe_done | exact reported | skip
  all_goals
    apply safe_call (by simp)
    intro r
    split
    · exact safe_done
    · exact safe_emit

theorem safe_args (index acc n) : SafeExit (arguments index acc n) 3 := by
  induction n generalizing index acc with
  | zero => exact safe_done
  | succ n ih =>
    rw [arguments]
    intro t h
    cases h with
    | @ask _ _ r tail _ h =>
      have safe : NoInstall tail := by
        dsimp only at h
        split at h
        · exact safe_words _ h
        · split at h
          · exact safe_done h
          · split at h
            · exact safe_done h
            · exact ih _ _ h
      exact fun _ mem => (List.mem_cons.mp mem).elim (by rintro rfl; simp) (safe _)

-- Applies to all arguments and every response stream admitted by the
-- interpreter, even a failed diagnostic write after the lock is released.
theorem conflict_exit {t} (h : Script.Runs program t 3) : NoInstall t :=
  safe_args _ _ _ h

end Tig
