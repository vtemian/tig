import MergeReceipt

namespace Tig.Tx
open Numbered WireFrame Continuity

variable {dir : UInt32} {load ops work replay review : Trace} {p : Proposal}
  {a b space : Dictionary} {seed : a.Seeded} {sb : b.Seeded} {ids : List Nat} {front : Bytes}
  {name id path : String} {args : List String} {t : Trace}

-- Branch and init specify the resulting database, not just its existence.
def AppliedAt (c : Graph.Codec) (hash : Disk.Seal) (base : Graph.Db) (rs : List Entry)
    (db : Graph.Db) (e : Entry) (guard : Nat) (batch : List Permit.Candidate) :=
  let d : Disk.Image := ⟨base,rs,cursor rs⟩
  Grant.Prepared c base batch db ∧ Disk.Proposed c hash d db e guard ∧
    Disk.Ready c hash (Disk.durable d db e)

theorem Fixed.apply_at {base db g xs ms} (h : Fixed dir front a seed work review p xs ms b sb)
    (keep : b.Keeps space) (auth : Authenticated g p.row.next p.target)
    (old : Disk.Consistent (space.codec g) b.sealOf ⟨base,entries (a.index seed) p.prior.rows.reverse,
      cursor (entries (a.index seed) p.prior.rows.reverse)⟩)
    (ready : Grant.Prepared (space.codec g) base (candidates b xs ms) db)
    (hit : Grant.Present space db p.row.next) :
    AppliedAt (space.codec g) b.sealOf base (entries (a.index seed) p.prior.rows.reverse) db
      (Permit.entry (b.index sb) p) (token (b.index sb) p.guardID) (candidates b xs ms) := by
  have target := h.target keep auth hit
  have digest := WireSeals.published h.extended _ (.head _)
  have grant := (Grant.authorize_eq old.tail _ _ _).trans h.permit
  exact ⟨ready,Grant.proposal ready target digest grant,Grant.transact old ready target digest grant⟩

def SharedAt (dir : UInt32) (load work ops : Trace) (p : Proposal) (rs : List Entry)
    (ids : List Nat) (b : Dictionary) (sb : b.Seeded) :=
  ∀ (image : Trace → Probe.Files) (pre : Trace), Probe.Stable dir (image pre) work →
    Visibility.Honors image dir pre (Renames.ordered p.batch) ops →
    let f := image pre
    let g := image (pre ++ ops)
    Installed f g p ∧ (Closed f (p.prior.rows.map Prod.fst) → Probe.Stable dir f load →
      ∃ space, b.Respects space ∧ WireCache.Recovered space f g rs ids b.sealOf ∧
        let db := baseDB space f g rs
        AppliedAt (space.codec g) b.sealOf db rs db (Permit.entry (b.index sb) p)
          (token (b.index sb) p.guardID) [])

theorem shared_at (opened : Opened dir p.prior replay load a seed ids front)
    (fixed : Fixed dir front a seed work work p [] [] b sb)
    (live : seen p.prior.log p.row.next = true) (saved : StoredAt dir work ops p) :
    SharedAt dir load work ops p (entries (a.index seed) p.prior.rows.reverse) ids b sb := by
  intro image pre stable host
  obtain ⟨grow,_,auth⟩ := saved image pre stable host
  refine ⟨⟨grow,auth.1,fun closed => Scan.append (closed.grow grow)
    (grow.tree (((closed_iff _ _).mp closed).published live))⟩,?_⟩
  intro closed earlier
  obtain ⟨space,keep,all⟩ := Dictionary.complete ((closed_iff _ _).mp closed) b sb
  have recovered := fixed.recover opened.cache earlier grow keep (all space (fun _ _ h => h))
  refine ⟨space,Dictionary.respects keep,recovered,?_⟩
  apply fixed.apply_at keep auth recovered.2.2.2.1 .done
  apply (Layers.membership _ _ _ _).1
  obtain ⟨e,mem,hit⟩ := List.any_eq_true.mp live
  have occurs : space.code p.row.next ∈
      (entries (a.index seed) p.prior.rows.reverse).map Entry.next := by
    rw [Dictionary.entries_kept seed (fixed.keep.trans keep) opened.old.1,Dictionary.next_codes]
    exact List.mem_map.mpr ⟨e,mem,congrArg space.code (beq_iff_eq.mp hit)⟩
  obtain ⟨r,belongs,eq⟩ := List.mem_map.mp occurs
  exact List.any_eq_true.mpr ⟨r,belongs,beq_iff_eq.mpr eq.symm⟩

theorem cli_branch (which : route args = some (path,["branch",name,id]))
    (run : Script.Runs (choose args) t 0) :
    ∃ dir load work ops ids front p, ∃ (a : Dictionary) (seed : a.Seeded) (b : Dictionary) (sb : b.Seeded),
      Success (.branch name id) path t dir [] p.prior load work ops a seed ids front p ∧
      validRef name = true ∧ Existing.latest p.prior name = [] ∧ BranchDecision.live p.prior id ∧
      p.batch = [] ∧ Publication.Approved dir p.prior [] (BranchDecision.row name id) none work p ∧
      Fixed dir front a seed work work p [] [] b sb ∧ StoredAt dir work ops p ∧
      SharedAt dir load work ops p (entries (a.index seed) p.prior.rows.reverse) ids b sb := by
  obtain ⟨dir,data,v,load,work,ops,ids,front,p,a,seed,ok,ran⟩ :=
    success (c := .branch name id) rfl (fun _ v => fork v name id) (fun _ _ => rfl) which run
  have yes : Publication.Approved dir v [] (BranchDecision.row name id) none work p :=
    Publication.approved ran
  have prior := yes.1
  subst v
  have ⟨_,_,_,_,⟨_,_,_,_,input,_⟩,opened,sent⟩ := ok
  have blank : data = [] := input.1
  subst data
  have decision := (BranchDecision.exact_code opened.loaded yes.2.2.2.2.1).symm.trans yes.2.2.2.2.2
  obtain ⟨fresh,live⟩ : Existing.latest p.prior name = [] ∧ BranchDecision.live p.prior id := by
    unfold BranchDecision.result at decision
    split at decision
    · split at decision
      · exact ⟨by assumption,by assumption⟩
      · contradiction
    · contradiction
  have empty := yes.2.1
  have key : p.row.next = id := congrArg Row.next yes.2.2.1
  have steps : Trial.Series dir [] [] p.batch := by rw [empty]; exact .nil _
  obtain ⟨b,sb,fixed⟩ := fixed_approval (ms := []) opened.old yes rfl steps
    (List.nil_sublist work) rfl (by simp)
  have target : Probe.Decoded dir p.batch p.row.next readSnapshot work (.ok p.target) := by
    rw [empty,key]
    exact yes.2.2.2.2.1.2.1
  have ⟨_,done⟩ := sent.objects
  have saved := stored_at (Probe.series steps) target done
  exact ⟨dir,load,work,ops,ids,front,p,a,seed,b,sb,ok,yes.2.2.2.2.1.1,fresh,live,empty,yes,
    fixed,saved,shared_at opened fixed (by rw [key]; exact BranchDecision.seen_live live) saved⟩

end Tig.Tx
