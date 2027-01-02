import ArgvResult

namespace Tig.Tx
open Numbered WireFrame Continuity

variable {dir : UInt32} {approval t : Trace} {p : Proposal} {front : Bytes}
  {a b space : Dictionary} {seed : a.Seeded} {sb : b.Seeded}
  {xs : List Trial} {ms : List Permit.Layout}

abbrev candidates (b : Dictionary) (xs : List Trial) (ms : List Permit.Layout) :=
  List.zipWith (Permit.ofTrial b) xs ms

-- All candidate fields survive extension, including the observed prior
-- token on a reuse. Key equality on its own would not imply this.
theorem candidates_kept {before after} (steps : Trial.Series dir before xs after)
    (names : ∀ x ∈ xs, b.Named x.key) (keep : b.Keeps space) :
    candidates space xs ms = candidates b xs ms := by
  induction steps generalizing ms with
  | nil => rfl
  | @cons x xs _ ran _ ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      have hit := Dictionary.stable keep (names x (.head _))
      have same : Permit.ofTrial space x m = Permit.ofTrial b x m := by
        simp only [Permit.ofTrial,← (Trial.proposed ran).1,hit]
      have tail := ih (ms := ms) (fun y h => names y (.tail _ h))
      simp only [candidates,List.zipWith_cons_cons,same] at tail ⊢
      rw [tail]

structure Fixed (dir : UInt32) (front : Bytes) (a : Dictionary) (seed : a.Seeded)
    (t approval : Trace) (p : Proposal) (xs : List Trial) (ms : List Permit.Layout)
    (b : Dictionary) (sb : b.Seeded) : Prop where
  bytes : p.bytes = Tx.bytes front p.prior p.row
  update : Wire.Update p
  keep : a.Keeps b
  cover : b.Covers p.nextView.rows.reverse
  trials : Trial.Series dir [] xs p.batch
  calls : (xs.flatMap Trial.calls).Sublist t
  raw : xs.map Trial.raw = ms.map Permit.Layout.raw
  batch : p.batch = (Trial.additions xs).reverse
  names : ∀ x ∈ xs, b.Named x.key
  keys : Grant.keys (candidates b xs ms) = Grant.tokens b ms
  review : ReviewFields.Form dir p.batch approval p.prior p.row p.guardID b
    (entries (a.index seed) p.prior.rows.reverse) (Permit.entry (b.index sb) p)
    (token (b.index sb) p.guardID)
  permit : Permit.authorize (entries (a.index seed) p.prior.rows.reverse)
    (Permit.entry (b.index sb) p) (token (b.index sb) p.guardID) (candidates b xs ms) = 1
  extended : Extended front (p.prior.rows.map Prod.fst) (lastSeal "" (p.prior.rows.map Prod.fst))
    a (entries (a.index seed) p.prior.rows.reverse) b (Permit.entry (b.index sb) p)
    p.row dir p.batch approval

theorem Fixed.written (h : Fixed dir front a seed t approval p xs ms b sb) :
    Written dir front a seed t approval p :=
  ⟨h.bytes,h.update,b,sb,xs,ms,h.keep,h.cover,h.trials,h.calls,h.raw,h.batch,h.keys,h.permit,h.extended⟩

-- Use the supplied trials, without choosing a new series after the
-- replay or re-numbering the rows for a later disk interpretation.
theorem fixed_approval {v pending row g} (old : Prefix v front a seed)
    (yes : Publication.Approved dir v pending row g approval p)
    (syntaxOk : (row.expected.isEmpty || hexWord 64 row.expected) = true)
    (steps : Trial.Series dir [] xs p.batch) (part : (xs.flatMap Trial.calls).Sublist t)
    (same : xs.map Trial.raw = ms.map Permit.Layout.raw) (valid : ∀ m ∈ ms, m.Valid p.row.next) :
    ∃ (b : Dictionary) (sb : b.Seeded), Fixed dir front a seed t approval p xs ms b sb := by
  have written := (record old yes syntaxOk (Permit.passed ⟨xs,steps,same,part⟩ valid)).2
  obtain ⟨rfl,rfl,rfl,rfl,⟨ref,_,fields⟩,one⟩ := yes
  let d := Trial.number a xs
  have added : a.Keeps d := (Trial.tagged seed steps.all).1
  have all : d.Covers p.prior.rows.reverse := fun s h => (old.1 s h).keep added
  obtain ⟨b,sb,grow,covered,form,_,_,auth⟩ := fields d (seed.grow added) all
  have keep := added.trans grow
  have complete : b.Covers p.nextView.rows.reverse := by
    simpa [Proposal.nextView] using covered
  have named := Grant.registered seed steps.all grow
  obtain ⟨keys,allowed⟩ := Permit.rows sb steps same valid
  have keyEq : Grant.keys (candidates b xs ms) = Grant.tokens b ms := by
    unfold Grant.keys candidates Grant.tokens
    change List.map (some ∘ Permit.Candidate.key) _ =
      List.map ((fun r => b.lookup (utf8 (address r))) ∘ Permit.Layout.raw) ms
    rw [← List.map_map,keys,← List.map_map (f := Permit.Layout.raw),← same,List.map_map,List.map_map]
    apply List.map_congr_left
    intro x h
    simp only [Function.comp_apply,← (Trial.proposed (steps.all x h)).1]
    exact (named x h).assigned.1.symm
  have permit := (auth _ allowed).trans one
  rw [← Dictionary.entries_kept seed added old.1] at permit form
  have ⟨target,aligned,_⟩ := form
  rw [List.map_reverse] at aligned
  exact ⟨b,sb,written.1,written.2.1,keep,complete,steps,part,same,by simpa using steps.batch,
    named,keyEq,form,permit,WireFrame.extend old.2 keep ref syntaxOk aligned target permit⟩

end Tig.Tx
