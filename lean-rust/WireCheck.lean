import WireReply
import Submission

namespace Tig.Numbered.WireCheck
open Correspondence WireIndex
variable {a b : Dictionary} {es : List WireEvent} {rs : List Entry} {name id : Bytes}

-- Separate the syntax verdict from the token checks so the lookup
-- theorem works for any byte string, including malformed input.
def Expected (a : Dictionary) (rows : List Entry) (name id : Bytes)
    (valid : Bool) (out : Option String) :=
  if valid then ∃ n i, a.lookup name = some n ∧ a.lookup id = some i ∧
    out = (if (cursor rows).1 = 0 then some "invalid journal"
      else if latest n rows = i then none else some "conflict")
  else out = some "invalid expected ID"

def check (es : List WireEvent) (name id : Bytes) (valid : Bool) : Option String :=
  if valid then
    if lastID name [] es = id then none else some "conflict"
  else some "invalid expected ID"

theorem equal {u v i j} (x : a.lookup u = some i) (y : a.lookup v = some j) :
    i = j ↔ u = v := by
  constructor
  · intro eq
    exact Dictionary.unique_token (x.trans (congrArg some eq)) y
  · rintro rfl
    exact Option.some.inj (x.symm.trans y)

theorem expected_from_journal (seed : a.Seeded) (h : Correspondence.Aligned a es rs)
    (present : (cursor rs).1 ≠ 0) (grow : a.Keeps b) {valid out}
    (read : Expected b rs name id valid out) : out = check es.reverse name id valid := by
  cases valid with
  | false => exact read
  | true =>
    obtain ⟨n,i,ref,key,rfl⟩ := read
    have same := equal (tip_after seed h grow ref) key
    simp [check,present,same]

theorem expected_tip (seed : a.Seeded) (h : Correspondence.Aligned a es rs)
    (present : (cursor rs).1 ≠ 0) (grow : a.Keeps b) {valid}
    (read : Expected b rs name id valid none) :
    valid = true ∧ lastID name [] es.reverse = id := by
  have ok := expected_from_journal seed h present grow read
  unfold check at ok
  split at ok
  · split at ok <;> first | contradiction | exact ⟨by assumption,by assumption⟩
  · contradiction

theorem precheck (v : View) (name id : String) :
    Probe.Precheck v name id = check (sequence (v.rows.reverse.map Prod.fst)).reverse
      (utf8 name) (utf8 id) (hexWord 64 id) := by
  unfold Probe.Precheck check
  rw [WireReply.last_view,show Numbered.history v.rows.reverse = v.log from rfl]
  cases valid : hexWord 64 id with
  | false => rfl
  | true =>
    have nz : utf8 id ≠ [] := by
      intro blank
      have empty : id = "" := utf8_injective blank
      subst id; contradiction
    cases head name v.log with
    | none => simp [Ne.symm nz]
    | some next =>
      have same : utf8 next = utf8 id ↔ next = id :=
        ⟨fun h => utf8_injective h,congrArg utf8⟩
      by_cases eq : next = id <;> simp [same,eq]

theorem stale_write {v : View} {name id d t} {α : Type} {out : Result α} {k : Unit → Probe α}
    (valid : hexWord 64 id = true)
    (stale : lastID (utf8 name) [] (sequence (v.rows.reverse.map Prod.fst)).reverse ≠ utf8 id)
    (h : Script.Runs ((v.expect name id >>= k).run d) t out) :
    t = [] ∧ out = .error "conflict" := by
  have ne : head name v.log ≠ some id := by
    intro hit
    rw [WireReply.last_view,show Numbered.history v.rows.reverse = v.log from rfl,hit] at stale
    exact stale rfl
  rw [preflight_stale v name id valid ne] at h
  cases h
  exact ⟨rfl,rfl⟩

-- Use the final dictionary and the original rows. Authorization may
-- still reject a bad candidate, but it cannot report CAS or guard failure.
theorem edit_check (seed : a.Seeded) (h : Correspondence.Aligned a es rs)
    (grow : a.Keeps b) {r : Entry} {guard next g}
    (ref : b.lookup name = some r.name) (old : b.lookup id = some r.expected)
    (target : b.lookup next = some r.next) (pin : b.lookup guard = some g)
    (current : lastID name [] es.reverse = id) (agree : guard = [] ∨ guard = next)
    (batch : List Permit.Candidate) :
    Permit.authorize rs r g batch = 0 ∨ Permit.authorize rs r g batch = 1 := by
  have tip := (equal (tip_after seed h grow ref) old).mpr current
  have guardOK : g = 0 ∨ g = r.next := agree.imp
    (equal pin (seed.grow grow).1).mpr (equal pin target).mpr
  unfold Permit.authorize
  split
  · rw [Log.decision_eq,Log.evaluate]
    rcases guardOK with rfl | rfl <;> simp [Log.observe,tip] <;> grind
  · exact .inl rfl

theorem prior_lookup (seed : a.Seeded) (h : Correspondence.Aligned a es rs) :
    a.lookup (prior es) = some (cursor rs).2 := by
  cases h with
  | nil => exact seed.1
  | cons p => exact p.stamp

theorem length (h : Correspondence.Aligned a es rs) : es.length = rs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem listed {i : Nat} {xs : List Entry} (h : i ∈ xs.map Entry.next) :
    published i xs = i := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [published]
    split
    · rfl
    · next miss =>
      rcases List.mem_cons.mp h with eq | tail
      · exact False.elim (miss (beq_iff_eq.mpr eq))
      · exact ih tail

-- The numeric branch outcome includes occupied-name priority. A free
-- name still requires an already published target in the old journal.
theorem branch_check (seed : a.Seeded) (h : Correspondence.Aligned a es rs)
    (ok : audit rs = true) (present : (cursor rs).1 ≠ 0) {e : WireEvent} {r : Entry}
    (fields : Fields a e es r) (ref : e.name ≠ []) (target : e.next ≠ [])
    (empty : e.expected = []) (hash : e.stamp ≠ []) (same : e.stamp = e.calculated)
    (kind : r.kind = 3) :
    Permit.authorize rs r 0 [] =
      if lastID e.name [] es.reverse = [] then (if e.next ∈ es.reverse.map WireEvent.next then 1 else 0)
      else 2 := by
  have absent := equal (tip_after seed h (b := a) (fun _ _ h => h) fields.name) seed.1
  have nameNZ := mt (equal fields.name seed.1).mp ref
  have targetNZ := mt (equal fields.next seed.1).mp target
  have stampNZ := mt (equal fields.stamp seed.1).mp hash
  have expected := (equal fields.expected seed.1).mpr empty
  have digest := (equal fields.stamp fields.calculated).mpr same
  have prev := (equal fields.previous (prior_lookup seed h)).mpr rfl
  have seq := fields.seq.trans (congrArg Nat.succ ((length h).trans (Log.sequence ok).symm))
  have pub : published r.next rs = r.next ↔ e.next ∈ es.reverse.map WireEvent.next := by
    change _ ↔ Listed e.next es.reverse
    rw [occurs h]
    constructor
    · intro yes
      have mem := (Log.found.mp (show published r.next rs ≠ 0 by rw [yes]; exact targetNZ)).2
      exact ⟨_,fields.next,List.mem_map.mpr mem⟩
    · rintro ⟨i,key,mem⟩
      cases Option.some.inj (key.symm.trans fields.next)
      exact listed mem
  by_cases missing : lastID e.name [] es.reverse = [] <;>
    simp [Permit.authorize,decision,precondition,parentage,successor,expected,kind,
      nameNZ,targetNZ,Ne.symm targetNZ,stampNZ,digest.symm,prev,seq,present,absent,pub,missing]

end Tig.Numbered.WireCheck
