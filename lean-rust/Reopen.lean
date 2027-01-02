import CanonicalObjects
import CanonicalLog
import Graph

namespace Tig

def Authenticated (files : Probe.Files) (key : String) (s : Snapshot) :=
  files key = some (snapshot s) ∧ address (snapshot s) = key ∧
  readSnapshot (snapshot s) = .ok s

theorem snapshot_auth {files key s}
    (h : Probe.inspect files (loadSnapshot [] key) = .ok s) :
    Authenticated files key s := by
  obtain ⟨bytes,read,rest⟩ := Probe.sequence h
  rw [Probe.inspect_lift] at rest
  obtain ⟨_,digest,source⟩ := load_backed read
  simp at source
  rw [(snapshot_inverse rest).1] at source digest rest
  exact ⟨source,digest,rest⟩

def Supported (files : Probe.Files) (index : Index) :=
  ∀ key s, index.lookup key = some s → Authenticated files key s

def Grounded (files : Probe.Files) (rows : List BoundRow) :=
  ∀ pair ∈ rows, Authenticated files pair.1.next pair.2

theorem attach_exact {files cache rows bound}
    (known : Supported files cache) (h : Probe.inspect files (attachRows cache rows) = .ok bound) :
    bound.map Prod.fst = rows ∧ Grounded files bound := by
  induction rows generalizing cache bound with
  | nil => cases h; exact ⟨rfl,by simp [Grounded]⟩
  | cons r rs ih =>
    rw [attachRows] at h
    have next : ∃ s, Authenticated files r.next s ∧
        Probe.inspect files (do return (r,s) :: (← attachRows ((r.next,s)::cache) rs)) =
        .ok bound := by
      cases eq : cache.lookup r.next with
      | none =>
        rw [eq] at h
        obtain ⟨s,read,rest⟩ := Probe.sequence h
        exact ⟨s,snapshot_auth read,rest⟩
      | some found =>
        rw [eq] at h
        exact ⟨found,known _ _ eq,h⟩
    obtain ⟨s,auth,rest⟩ := next
    obtain ⟨tail,more,out⟩ := Probe.sequence rest
    have ext : Supported files ((r.next,s)::cache) := by
      intro key t hit
      by_cases same : key = r.next
      · simp [same] at hit
        cases hit
        exact same.symm ▸ auth
      · simp [List.lookup,beq_eq_false_iff_ne.mpr same] at hit
        exact known _ _ hit
    obtain ⟨eq,ground⟩ := ih ext more
    cases out
    refine ⟨by simp [eq],?_⟩
    intro p mem
    rcases List.mem_cons.mp mem with first | old
    · subst p; exact auth
    · exact ground p old

theorem opened {files v} (h : Probe.inspect files openView = .ok v) :
    files "journal" = some (encodeLog (v.rows.map Prod.fst)) ∧ v.rows ≠ [] ∧
      Grounded files v.rows := by
  unfold openView at h
  obtain ⟨raw,get,rest⟩ := Probe.sequence h
  cases raw with
  | none => contradiction
  | some bytes =>
    dsimp only at rest
    obtain ⟨rs,decode,more⟩ := Probe.sequence rest
    rw [Probe.inspect_lift] at decode
    obtain ⟨bound,attach,done⟩ := Probe.sequence more
    obtain ⟨same,good⟩ := attach_exact (by simp [Supported]) attach
    obtain ⟨canonical,present⟩ := log_canonical decode
    split at done
    · cases done
      simp [canonical] at get
      exact ⟨by rw [same]; exact get, fun eq => present (by change bound = [] at eq; rw [← same,eq]; rfl),good⟩
    · contradiction

theorem grounded_immutable {files rows} (good : Grounded files rows) :
    Immutable (events rows) := by
  intro a ha b hb eq
  simp only [events,List.mem_map,List.mem_reverse] at ha hb
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨q,hq,rfl⟩ := hb
  have ap := good p hp
  have aq := good q hq
  change p.1.next = q.1.next at eq
  have read := ap.1
  rw [eq,aq.1] at read
  have same := ap.2.2
  rw [← Option.some.inj read,aq.2.2] at same
  simp [bindEvent,Row.attach,Except.ok.inj same]

-- Remove the abstract immutability premise from stale retry rejection:
-- a successful fresh replay obtained all parents from one file map.
theorem reopened_noABA {files v} (read : Probe.inspect files openView = .ok v)
    (p : Proposal) {disk old retry g} (expect : p.event.expected = some old)
    (later : Runs (restart p.prior.log p.event p.guardID .synced disk) v.log)
    (same : Event.name retry = p.row.name) (staleID : retry.expected = some old) :
    check v.log retry g = .conflict :=
  p.noABA expect later (grounded_immutable (opened read).2.2) same staleID

end Tig
