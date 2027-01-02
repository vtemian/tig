import Edges

namespace Tig.Numbered.Storage

-- Address tokens and body tokens are separate spaces. Body equality
-- compares complete bytes even for two bodies with the same digest.
def body : Bytes → Nat
  | [] => 1
  | b::bs => 1 + b.toNat + 256 * body bs

theorem positive (xs : Bytes) : 0 < body xs := by
  cases xs <;> rw [body] <;> omega

theorem injective : Function.Injective body := by
  intro xs
  induction xs with
  | nil =>
    intro ys same
    cases ys with
    | nil => rfl
    | cons b bs => rw [body,body] at same; have := positive bs; omega
  | cons a xs ih =>
    intro ys same
    cases ys with
    | nil => rw [body,body] at same; have := positive xs; omega
    | cons b bs =>
      rw [body,body] at same
      have ha := a.toNat_lt
      have hb := b.toNat_lt
      have ab : a = b := UInt8.toNat_inj.mp (by omega)
      have tail : xs = bs := ih (by omega)
      rw [ab,tail]

def prior : Option Bytes → Nat
  | none => 0
  | some raw => body raw

-- Numeric tags from specs/Lib.antt. Zero rejects, one reuses, two inserts.
def stage (key calculated old proposed : Nat) : Nat :=
  if key == 0 || proposed == 0 || key != calculated then 0
  else if old == 0 then 2 else if old == proposed then 1 else 0

def install (db : Nat → Nat) (key calculated proposed i : Nat) :=
  if stage key calculated (db key) proposed == 2 && i == key then proposed else db i

theorem preserves (db : Nat → Nat) (k h p i : Nat) (old : db i ≠ 0) :
    install db k h p i = db i := by
  by_cases eq : i = k
  · subst i
    unfold install stage
    simp [old]
    split <;> simp_all <;> split <;> simp_all
  · simp [install,eq]

theorem lookup (db : Nat → Nat) (k h p : Nat) (ok : stage k h (db k) p ≠ 0) :
    install db k h p k = p := by
  unfold install
  unfold stage at *
  split at ok
  · contradiction
  · next valid =>
    split at ok
    · next empty => rw [if_neg valid,if_pos empty]; simp
    · split at ok
      · next same => rw [eq_of_beq same]; simp
      · contradiction

def outcome (before : Batch) : Result (String × Batch) → Nat
  | .error _ => 0
  | .ok (_,after) => if after.length = before.length then 1 else 2

private theorem current (f : Probe.Files) (before : Batch) (raw : Bytes) :
    Probe.inspect f (probeFile before (address raw)) =
      .ok (overlay f before (address raw)) := by
  unfold probeFile overlay
  rw [address_valid]
  cases h : before.lookup (address raw) <;> simp [Probe.inspect,Option.or]

private theorem result (f : Probe.Files) (before : Batch) (raw : Bytes) :
    Probe.inspect f (Tig.stage before raw) =
      (reserveFile (overlay f before (address raw)) raw before (address raw)).map
        (fun after => (address raw,after)) := by
  simp only [Tig.stage,Probe.inspect_bind,current,Probe.inspect_lift,Probe.inspect_pure]
  simp only [Bind.bind,Except.bind]
  cases reserveFile (overlay f before (address raw)) raw before (address raw) <;> rfl

theorem decision_exact (f : Probe.Files) (before : Batch) (raw : Bytes)
    (key : Nat) (nz : key ≠ 0) :
    outcome before (Probe.inspect f (Tig.stage before raw)) =
      stage key key (prior (overlay f before (address raw))) (body raw) := by
  rw [result]
  have present := Nat.ne_of_gt (positive raw)
  cases overlay f before (address raw) with
  | none =>
    rw [absent_insert]
    simp [Except.map,outcome,stage,prior,nz,present]
  | some old =>
    have used := Nat.ne_of_gt (positive old)
    have same : body old = body raw ↔ old = raw := injective.eq_iff
    by_cases eq : old = raw
    · subst old
      simp [reserveFile,verified,reserve,Except.map,Bind.bind,Except.bind,Pure.pure,
        Except.pure,outcome,stage,prior,nz,present]
    · by_cases hash : address old = address raw <;>
        simp [reserveFile,verified,reserve,Except.map,Bind.bind,Except.bind,Pure.pure,
          Except.pure,outcome,stage,prior,nz,present,used,same,eq,hash]

def Tracks (a : Dictionary) (f : Probe.Files) (db : Nat → Nat) :=
  ∀ s, a.Named s → db (a.code s) = prior (f s)

theorem tracked (a : Dictionary) (f : Probe.Files) :
    Tracks a f (fun i => prior (a.fetch f i)) := by
  intro s mem
  simp [Dictionary.fetch,mem.assigned.2.1,decoded_utf8]

-- The staging overlay changes in exactly the locations selected by the
-- numeric installation. The claim includes objects already in the batch.
theorem installed {a : Dictionary} {f before db raw k after}
    (seed : a.Seeded) (tracks : Tracks a (overlay f before) db)
    (named : a.Named (address raw))
    (ok : Probe.inspect f (Tig.stage before raw) = .ok (k,after)) :
    Tracks a (overlay f after) (install db (a.code k) (a.code (address raw)) (body raw)) := by
  have decision := decision_exact f before raw (a.code (address raw))
    ((a.index seed).positive _)
  rw [ok,← tracks _ named] at decision
  rw [result] at ok
  generalize prev : overlay f before (address raw) = priorBytes at ok
  cases priorBytes with
  | none =>
    rw [absent_insert] at ok
    cases ok
    intro s mem
    by_cases eq : s = address raw
    · subst s
      rw [lookup _ _ _ _ (by rw [← decision]; simp [outcome])]
      simp [overlay,prior]
    · have diff : a.code s ≠ a.code (address raw) := fun h =>
        eq ((a.index seed).unique h)
      rw [install,if_neg (by simp [diff]),tracks _ mem]
      simp [overlay,List.lookup,beq_eq_false_iff_ne.mpr eq]
  | some old =>
    cases stored : reserveFile (some old) raw before (address raw) with
    | error => rw [stored] at ok; contradiction
    | ok batch =>
      rw [stored] at ok
      cases ok
      obtain ⟨rfl,_,_⟩ := occupied_immutable stored
      intro s mem
      rw [install,← decision]
      simp [outcome,tracks _ mem]

-- The row's additional shape and child tests are checked against the
-- decoded image. At a closed root they leave the staging decision intact.
def row (a : Dictionary) (f : Probe.Files) (k calculated old proposed : Nat) :=
  if a.validLinks f k then stage k calculated old proposed else 0

theorem root_row {a : Dictionary} {f g before raw}
    (src : a.Source g (address raw) raw) (root : a.Root g (address raw)) :
    row a g (a.code (address raw)) (a.code (address raw))
      (prior (overlay f before (address raw))) (body raw) =
      outcome before (Probe.inspect f (Tig.stage before raw)) := by
  rw [row,if_pos (root.valid (.refl g)).1]
  have pos := (src.read (b := a) (fun _ _ h => h) (.refl g)).1
  exact (decision_exact f before raw _ (Nat.ne_of_gt pos)).symm

end Tig.Numbered.Storage
