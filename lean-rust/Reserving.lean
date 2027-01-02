import Saved
import Granted
import Reconstructed

namespace Tig.Numbered.Grant
open Graph Dictionary

-- Failed commands cannot obtain a changed pending batch. Include the
-- actual diagnostic call and allow even that write to fail.
theorem refusal {dir batch raw t e out code}
    (run : Script.Runs ((Tig.stage batch raw).run dir) t (.error e))
    (reporting : Script.Runs (report (.error e)) out code) :
    Probe.Refused dir batch raw t e ∧ code = 1 ∧
      ∃ reply, out = [(⟨.write,2,line (utf8 e)⟩,reply)] := by
  obtain ⟨r,h,_⟩ := delivery reporting
  have failed := Probe.refused run
  refine ⟨failed,(diagnostic reporting).trans ?_,r,h⟩
  rcases failed with probed | ⟨_,_,(_ | _)⟩
  · generalize eq : (Except.error e : Result (Option Bytes)) = result at probed
    cases probed <;> try contradiction
    case opened => split at eq <;> cases eq; decide
    all_goals cases eq; decide
  · rename_i bad; rw [bad.2]; decide
  · rename_i bad; rw [bad.2.2]; decide

def Live (a : Dictionary) (f : Probe.Files) (db : Db) :=
  ∀ key, a.Leaf f key → db (a.code key) ≠ 0

theorem initial {a : Dictionary} {f g} (grow : Extends f g) (rs) :
    Live a f (Layers.index (a.available f) (a.codec g) rs) := by
  intro key leaf
  obtain ⟨eq,nz⟩ := leaf.indexed grow
  have part := (Layers.keep_blobs _ _ _ (eq.symm ▸ nz)).trans eq
  rw [Layers.keep_parts _ _ _ _ (part.symm ▸ nz),part]
  exact nz

-- The name at a live index must be the digest of the bytes. This
-- justifies using Extends, which says nothing about metadata files.
theorem backing {a : Dictionary} {f g db} (grow : Extends f g)
    (ok : Layers.Backed (a.available f) db) : Layers.Backed (a.available g) db := by
  intro i hit
  obtain ⟨same,has⟩ := ok i hit
  refine ⟨same,?_⟩
  unfold available at has ⊢
  cases read : a.fetch f i with
  | none => simp [read] at has
  | some raw =>
    simp [read] at has
    simp [Dictionary.fetch,has,decoded_utf8] at read
    simp [Dictionary.fetch,has,decoded_utf8,grow _ _ (address_valid raw) read]

theorem Prepared.append {c a b d xs ys}
    (first : Prepared c a xs b) (last : Prepared c b ys d) :
    Prepared c a (xs ++ ys) d := by
  induction first with
  | done => exact last
  | stage _ ih => exact .stage (ih last)
  | reuse miss _ ih => exact .reuse miss (ih last)

-- The caller supplies the edge observations in the *preceding* db.
-- No validity or permission to write the row is assumed here.
def Matches (a : Dictionary) (g : Probe.Files) (db : Db) (m : Permit.Layout) :=
  let info := a.decode m.raw
  info.kind = m.kind ∧ info.tag = m.tag ∧
    info.children.map (Graph.read (a.codec g) db) = m.edges

def next (a : Dictionary) (g : Probe.Files) (db : Db) (key : String) :=
  write (a.codec g) db (a.code key) (a.code key)

theorem staged {a : Dictionary} {dir f g db base prior x m}
    (ran : Trial.Ran dir x) (named : a.Named x.key)
    (actual : Probe.inspect f (Tig.stage x.before x.raw) = .ok (x.key,x.after))
    (fresh : Fresh f x.before) (grow : Extends (overlay f x.after) g)
    (backed : Layers.Backed (a.available (overlay f x.before)) db)
    (earlier : Prepared (a.codec g) base prior db)
    (same : x.raw = m.raw) (shape : Matches a g db m) :
    let new := next a g db x.key
    new (a.code x.key) = a.code x.key ∧
      Layers.Backed (a.available (overlay f x.after)) new ∧
      Prepared (a.codec g) base (prior ++ [Permit.ofTrial a x m]) new ∧
      (Live a (overlay f x.before) db → Live a (overlay f x.after) new) := by
  obtain ⟨hash,valid,sub,file⟩ := Tig.reserved fresh actual
  have src : a.Source (overlay f x.after) x.key x.raw :=
    ⟨named,hash.symm,file.materialized⟩
  obtain ⟨nz,has,digest⟩ := src.realize grow
  have diagonal := fun h => (backed (a.code x.key) h).1
  have bound : next a g db x.key (a.code x.key) = a.code x.key := by
    apply Storage.lookup
    rw [digest]
    by_cases miss : db (a.code x.key) = 0
    · simp [Storage.stage,nz,miss]
    · simp [Storage.stage,nz,diagonal miss]
  have free (no : x.reused = false) : db (a.code x.key) = 0 := by
    apply Classical.byContradiction
    intro hit
    have old := (backed _ hit).2
    rcases (Trial.proposed ran).2 with reuse | ⟨_,eq,_⟩
    · simp [no] at reuse
    rw [eq] at valid
    have absent : f x.key = none := valid.free _ (.head _)
    have unused : x.key ∉ x.before.map Prod.fst := (List.nodup_cons.mp valid.unique).1
    have miss : x.before.lookup x.key = none := List.lookup_eq_none_iff.mpr (by
      intro p mem
      have diff : x.key ≠ p.1 := fun e => unused (e ▸ List.mem_map_of_mem mem)
      simp [diff])
    simp [available,Dictionary.fetch,named.assigned.2.1,decoded_utf8,overlay,miss,absent] at old
  refine ⟨bound,?_,earlier.append ?_,?_⟩
  · intro i hit
    by_cases eq : i = a.code x.key
    · subst i; exact ⟨bound,has⟩
    · have kept : next a g db x.key i = db i := other _ _ _ _ _ eq
      rw [kept] at hit ⊢
      exact backing (valid.grows sub) backed _ hit
  · have row : Permit.ofTrial a x m =
        { candidate (a.codec g) db (a.code x.key) (a.code x.key) with
          prior := if x.reused then a.code x.key else 0 } := by
      have info : (a.codec g).info (a.code x.key) = a.decode m.raw :=
        (src.info grow).trans (congrArg a.decode same)
      simp only [Permit.ofTrial,candidate,← hash,digest,kind,if_neg nz,info,
        shape.1,shape.2.1,shape.2.2]
    rw [row]
    cases again : x.reused with
    | false =>
      have prep := Prepared.stage (c := a.codec g) (db := db) (k := a.code x.key)
        (b := a.code x.key) .done
      simp only [candidate,free again] at prep
      exact prep
    | true =>
      by_cases miss : db (a.code x.key) = 0
      · exact .reuse miss .done
      · have eq := diagonal miss
        have prep := Prepared.stage (c := a.codec g) (db := db) (k := a.code x.key)
          (b := a.code x.key) .done
        simp only [candidate,eq] at prep
        exact prep
  · intro live q leaf
    by_cases eq : q = x.key
    · subst q; rw [bound]; exact nz
    have unchanged : overlay f x.after q = overlay f x.before q := by
      rcases (Trial.proposed ran).2 with reuse | insert
      · rw [reuse.2.1]
      · simp [insert.2.1,overlay,List.lookup,beq_eq_false_iff_ne.mpr eq]
    have old := live q (by simpa only [Leaf,Source,unchanged] using leaf)
    rw [next,Graph.extend _ _ _ _ _ old]
    exact old

end Tig.Numbered.Grant
