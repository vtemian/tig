import Digest

namespace Tig.SHA.Schedule

-- Functional model of the three bounded loops in src/hash.rt. The
-- constants are the decimal table in specs/Lib.antt, independent of
-- the hexadecimal literals in the executable straight-line code.
def constants : List UInt32 := [
  1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993, 2453635748, 2870763221,
  3624381080, 310598401, 607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580,
  3835390401, 4022224774, 264347078, 604807628, 770255983, 1249150122, 1555081692, 1996064986,
  2554220882, 2821834349, 2952996808, 3210313671, 3336571891, 3584528711, 113926993, 338241895,
  666307205, 773529912, 1294757372, 1396182291, 1695183700, 1986661051, 2177026350, 2456956037,
  2730485921, 2820302411, 3259730800, 3345764771, 3516065817, 3600352804, 4094571909, 275423344,
  430227734, 506948616, 659060556, 883997877, 958139571, 1322822218, 1537002063, 1747873779,
  1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298 ]

abbrev Input := Fin 64 → UInt32
abbrev Words := List UInt32

def get (w : Words) (i : Nat) := w[i]?.getD 0
def read (b : Input) (i : Nat) := if h : i < 64 then b ⟨i,h⟩ else 0

def word (b : Input) (i : Nat) :=
  let j := i * 4
  (read b j <<< 24) ||| (read b (j+1) <<< 16) ||| (read b (j+2) <<< 8) ||| read b (j+3)

def seed (b : Input) : Nat → Words
  | 0 => List.replicate 64 0
  | i+1 => (seed b i).set i (word b i)

def next (w : Words) (i : Nat) :=
  expand (get w i) (get w (i+1)) (get w (i+9)) (get w (i+14))

def schedule (b : Input) : Nat → Words
  | 0 => seed b 16
  | i+1 => let w := schedule b i; w.set (i+16) (next w i)

def rounds (s : State) (w : Words) : Nat → State
  | 0 => s
  | i+1 => round (rounds s w i) (get constants i) (get w i)

def finish (s t : State) : State :=
  ⟨s.a+t.a,s.b+t.b,s.c+t.c,s.d+t.d,s.e+t.e,s.f+t.f,s.g+t.g,s.h+t.h⟩

def compression (s : State) (b : Input) := finish s (rounds s (schedule b 48) 64)

variable (b : Input) {i j : Nat}

theorem advance (i : Nat) (lt : i < 64) : (i+1) % USize.size = i+1 :=
  Nat.mod_eq_of_lt (by have := USize.le_size; omega)

theorem word_init : seed b 0 = List.replicate 64 0 := rfl
theorem offset_init : schedule b 0 = seed b 16 := rfl
theorem step_init (s : State) (w : Words) : rounds s w 0 = s := rfl

theorem seed_length (i : Nat) : (seed b i).length = 64 := by
  induction i <;> simp [seed, *]

theorem width (i : Nat) : (schedule b i).length = 64 := by
  induction i <;> simp [schedule,seed_length, *]

private theorem at_set (w : Words) (x : UInt32) (ok : i < w.length) :
    get (w.set i x) i = x ∧ ∀ j, j ≠ i → get (w.set i x) j = get w j := by
  refine ⟨by simp [get,ok],fun j ne => ?_⟩
  simp [get,Ne.symm ne]

theorem word_preserved (lt : i < 16) :
    let w := seed b i
    let j := i*4
    (i+1) % USize.size = i+1 ∧ j+3 < 64 ∧
    seed b (i+1) = w.set i (word b i) ∧ get (seed b (i+1)) i = word b i ∧
    ∀ k, k ≠ i → get (seed b (i+1)) k = get w k :=
  ⟨advance i (by omega),by omega,rfl,at_set _ _ (by rw [seed_length]; omega)⟩

theorem offset_preserved (lt : i < 48) :
    let w := schedule b i
    let k := i+16
    (i+1) % USize.size = i+1 ∧ k < 64 ∧
    schedule b (i+1) = w.set k (expand (get w (k-16)) (get w (k-15))
      (get w (k-7)) (get w (k-2))) ∧ get (schedule b (i+1)) k = next w i ∧
    ∀ j, j ≠ k → get (schedule b (i+1)) j = get w j := by
  refine ⟨advance i (by omega),by omega,?_,at_set (schedule b i) (next (schedule b i) i)
    (i := i+16) (by rw [width]; omega)⟩
  simp only [schedule,next,Nat.add_sub_cancel]
  rw [show i+16-15 = i+1 by omega,show i+16-7 = i+9 by omega,show i+16-2 = i+14 by omega]

theorem step_preserved (s : State) (lt : i < 64) :
    let w := schedule b 48
    (i+1) % USize.size = i+1 ∧ i < constants.length ∧ i < w.length ∧
    rounds s w (i+1) = round (rounds s w i) (get constants i) (get w i) :=
  ⟨advance i lt,by rw [show constants.length = 64 from rfl]; exact lt,by rw [width]; exact lt,rfl⟩

private theorem seed_kept (endIndex : Nat) (bound : endIndex ≤ 16) (lt : i < endIndex) :
    get (seed b endIndex) i = word b i := by
  induction endIndex with
  | zero => omega
  | succ k ih =>
    have step := (word_preserved b (i := k) (by omega)).2.2.2
    by_cases h : i = k
    · subst k; exact step.1
    · rw [step.2 _ h,ih (by omega) (by omega)]

theorem stable {k} (less : j ≤ k) (bound : k ≤ 48) (early : i < j+16) :
    get (schedule b k) i = get (schedule b j) i := by
  induction k with
  | zero => rw [show j = 0 by omega]
  | succ k ih =>
    by_cases eq : j = k+1
    · rw [eq]
    rw [(offset_preserved b (i := k) (by omega)).2.2.2.2 i (by omega),ih (by omega) (by omega)]

def W (b : Input) := get (schedule b 48)

theorem initial_word (lt : i < 16) : W b i = word b i := by
  rw [W,stable b (j := 0) (by decide) (by decide) lt,offset_init,seed_kept b _ (by decide) lt]

theorem expanded_word (lt : i < 48) :
    W b (i+16) = expand (W b i) (W b (i+1)) (W b (i+9)) (W b (i+14)) := by
  have before (j) (early : j < i+16) : W b j = get (schedule b i) j :=
    stable b (by omega) (by decide) early
  rw [before i (by omega),before (i+1) (by omega),before (i+9) (by omega),before (i+14) (by omega)]
  exact (stable b (j := i+1) (by omega) (by decide) (by omega)).trans (offset_preserved b lt).2.2.2.1

end Tig.SHA.Schedule
