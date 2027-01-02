import Encoding
import StringLoop

namespace Tig

theorem decoded_utf8 (s : String) : string? (utf8 s) = some s :=
  Encoding.ofBytes Encoding.character s

theorem utf8_injective : Function.Injective utf8 := by
  intro a b eq
  have same := decoded_utf8 a
  rw [eq,decoded_utf8] at same
  exact (Option.some.inj same).symm

theorem utf8_bound (s : String) : (utf8 s).length ≤ 4 * s.length := by
  change (s.data.flatMap String.utf8EncodeChar).length ≤ 4 * s.data.length
  induction s.data with
  | nil => simp
  | cons c xs ih =>
    rw [List.flatMap_cons,List.length_append,String.length_utf8EncodeChar,List.length_cons]
    have := c.utf8Size_le_four
    omega

theorem short_strings : ShortStrings := by
  intro s short
  exact ⟨by have := utf8_bound s; omega,decoded_utf8 s⟩

theorem names_consistent (f : Probe.Files) : Probe.Names f :=
  fun _ _ h => congrArg f (utf8_injective h)

-- The writer certificate no longer needs caller-supplied codec laws.
theorem Prepared.certified {f data p c v}
    (built : Prepared f data p c v) (healthy : ClosedLog f v.log)
    (limit : BoundedObjects (overlay f p.batch)) :
    Ready f v p ∧ Admitted f p ∧ Recoverable (overlay f p.batch) (installed p) :=
  built.certificate healthy utf8_injective short_strings limit

end Tig
