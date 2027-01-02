import Disk

namespace Tig.Numbered.Grant
open Graph

-- Observation is independent of permission. A previous attempt can
-- leave the same physical file behind without occupying a logical slot.
def reused (c : Codec) (db : Db) (k b : Nat) : Permit.Candidate :=
  { candidate c db k b with prior := b }

theorem detached (x : Permit.Candidate)
    (ok : Permit.row { x with prior := x.proposed } ≠ 0) :
    Permit.row { x with prior := 0 } = 2 := by
  obtain ⟨eq,nz,body,shape,links,_⟩ := Graph.accepted ok
  simp only at eq nz body shape links
  simp [Permit.row,shape,links,Storage.stage,← eq,nz,body]

inductive Prepared (c : Codec) : Db → List Permit.Candidate → Db → Prop where
  | done {db} : Prepared c db [] db
  | stage {db k b xs new} : Prepared c (write c db k b) xs new →
      Prepared c db (candidate c db k b::xs) new
  | reuse {db k b xs new} : db k = 0 → Prepared c (write c db k b) xs new →
      Prepared c db (reused c db k b::xs) new

theorem allowed {next x} (ok : Permit.permitted next x = true) :
    Permit.row x ≠ 0 ∧ (x.kind = 3 → x.key = next) := by
  unfold Permit.permitted at ok
  split at ok
  · contradiction
  · next valid =>
    refine ⟨bne_iff_ne.mp ok,fun root => ?_⟩
    simpa [root] using valid

theorem gather {c next old db xs new} (made : Prepared c db xs new)
    (prior : Writes c next old db) (ok : xs.all (Permit.permitted next) = true) :
    Writes c next old new := by
  induction made with
  | done => exact prior
  | stage _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨check,tip⟩ := allowed ok.1
    exact ih (.put prior check tip) ok.2
  | @reuse db k b xs new absent _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨check,tip⟩ := allowed ok.1
    have insert : Graph.check c db k b = 2 := by
      have proved := detached (candidate c db k b) check
      simpa only [Graph.check,candidate,absent] using proved
    exact ih (.put prior (by rw [insert]; decide) tip) ok.2

-- Rattle receives the durable cursor separately from the rows.
def authorize (d : Disk.Image) (e : Entry) (g : Nat) (xs : List Permit.Candidate) :=
  if xs.all (Permit.permitted e.next) then Log.evaluate d.marker e (Log.observe e d.rows) g else 0

theorem authorize_eq {d : Disk.Image} (aligned : cursor d.rows = d.marker) (e g xs) :
    authorize d e g xs = Permit.authorize d.rows e g xs := by
  simp only [authorize,Permit.authorize,Log.decision_eq,aligned]

theorem proposal {c hash d new e g xs} (made : Prepared c d.db xs new)
    (target : Disk.target c new e.next = Log.target e)
    (digest : e.calculated = Disk.digest hash e) (ok : authorize d e g xs = 1) :
    Disk.Proposed c hash d new e g := by
  unfold authorize at ok
  split at ok
  · next batchOK => exact ⟨gather made .empty batchOK,target,digest,ok⟩
  · contradiction

theorem transact {c hash d new e g xs} (good : Disk.Consistent c hash d)
    (made : Prepared c d.db xs new) (target : Disk.target c new e.next = Log.target e)
    (digest : e.calculated = Disk.digest hash e) (ok : authorize d e g xs = 1) :
    Disk.Ready c hash (Disk.durable d new e) :=
  Disk.commit good (proposal made target digest ok)

theorem from_planner {c hash d new e g xs} (good : Disk.Consistent c hash d)
    (made : Prepared c d.db xs new) (target : Disk.target c new e.next = Log.target e)
    (digest : e.calculated = Disk.digest hash e) (ok : Permit.authorize d.rows e g xs = 1) :
    Disk.Ready c hash (Disk.durable d new e) :=
  transact good made target digest ((authorize_eq good.tail e g xs).trans ok)

end Tig.Numbered.Grant
