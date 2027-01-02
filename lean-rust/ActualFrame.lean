import PreparedEffect
import CanonicalLog

namespace Tig.Tx
open Numbered WireFrame Continuity

variable {dir : UInt32} {v : View} {row : Row} {g : Option String} {p : Proposal}
  {review t : Trace} {pending : Batch} {ms : List Permit.Layout}
  {front : Bytes} {a : Dictionary} {seed : a.Seeded}

def Prefix (v : View) (front : Bytes) (a : Dictionary) (seed : a.Seeded) :=
  let rows := v.rows.map Prod.fst
  a.Covers v.rows.reverse ∧
  OpenPrefix front rows (lastSeal "" rows) a (entries (a.index seed) v.rows.reverse)

theorem initial (seed : a.Seeded) : Prefix .blank magic a seed :=
  ⟨by simp [Dictionary.Covers,View.blank,Dictionary.symbols],fresh seed⟩

theorem replayed (h : WireCache.Loaded dir t v) :
    ∃ left right bytes, t = left ++ right ∧
      Script.Runs ((Probe.get "journal").run dir) left (.ok (some bytes)) ∧
      readLog bytes = .ok (v.rows.map Prod.fst) ∧
      ∃ (d : Dictionary) (sd : d.Seeded) (table : WireCache.Table) (ids : List Nat),
        let rows := v.rows.map Prod.fst
        let stamp := lastSeal "" rows
        let rs := entries (d.index sd) v.rows.reverse
        Prefix v (magic ++ prefixRows "" rows) d sd ∧ WireCache.Cached d dir [] rs table ids right ∧
        Replayed d d (written rows).reverse (utf8 stamp) rs (utf8 stamp) ids := by
  obtain ⟨_,_,_,eq,file,read,_,_,d,sd,cover,opened,table,ids,cache,replay⟩ := h
  exact ⟨_,_,_,eq,file,read,d,sd,table,ids,⟨cover,opened⟩,cache,replay⟩

def bytes (front : Bytes) (v : View) (row : Row) :=
  let stamp := lastSeal "" (v.rows.map Prod.fst)
  kept front row stamp ++ (frame "" ++ frame (row.seal stamp))

-- Bind one batch of trials to the old numeric entries, the target read,
-- the approval, and the journal bytes used by the executable install.
def Written (dir : UInt32) (front : Bytes) (a : Dictionary) (seed : a.Seeded)
    (t review : Trace) (p : Proposal) :=
  let rows := p.prior.rows.map Prod.fst
  let rs := entries (a.index seed) p.prior.rows.reverse
  p.bytes = bytes front p.prior p.row ∧ Wire.Update p ∧
  ∃ (b : Dictionary) (sb : b.Seeded) (xs : List Trial) (ms : List Permit.Layout),
    let i := b.index sb
    let e := Permit.entry i p
    let batch := List.zipWith (Permit.ofTrial b) xs ms
    a.Keeps b ∧ b.Covers p.nextView.rows.reverse ∧
    Trial.Series dir [] xs p.batch ∧ (xs.flatMap Trial.calls).Sublist t ∧
    xs.map Trial.raw = ms.map Permit.Layout.raw ∧
    p.batch = (Trial.additions xs).reverse ∧
    Grant.keys batch = ms.map (fun m => b.lookup (utf8 (address m.raw))) ∧
    Permit.authorize rs e (token i p.guardID) batch = 1 ∧
    Extended front rows (lastSeal "" rows) a rs b e p.row dir p.batch review

private theorem update {b : Dictionary} (sb : b.Seeded) (all : b.Covers p.nextView.rows.reverse)
    (read : Probe.Decoded dir p.batch p.row.next readSnapshot review (.ok p.target))
    (log : readLog (bytes front p.prior p.row) = .ok (p.prior.rows.map Prod.fst ++ [p.row])) :
    p.bytes = bytes front p.prior p.row ∧ Wire.Update p := by
  have eq : p.bytes = bytes front p.prior p.row := (log_canonical log).1.symm
  obtain ⟨raw,_,hash,parse⟩ := read.success
  rw [(snapshot_inverse parse).1] at hash parse
  have stamp := (Permit.frame sb all).2
  rw [List.reverse_reverse] at stamp
  have audited : Wire.Audited (p.nextView.rows.map Prod.fst) :=
    ⟨p.nextView,b,sb,rfl,all,(audit_exact _ _).trans p.nextView.checked,
      Dictionary.rows_sealed sb all,stamp⟩
  rw [Proposal.nextView] at audited
  exact ⟨eq,hash,parse,by rw [eq]; exact log,by simpa using audited⟩

theorem record (old : Prefix v front a seed)
    (yes : Publication.Approved dir v pending row g review p)
    (syntaxOk : (row.expected.isEmpty || hexWord 64 row.expected) = true)
    (passed : Permit.Passed dir t p ms) :
    Tip v row ∧ Written dir front a seed t review p := by
  obtain ⟨rfl,rfl,rfl,rfl,⟨valid,read,fields⟩,_⟩ := yes
  obtain ⟨cover,opened⟩ := old
  obtain ⟨xs,d,trials,part,same,batch,keep,later⟩ := passed a seed
  have all : d.Covers p.prior.rows.reverse := by
    intro x h
    obtain ⟨n,assigned⟩ := cover x h
    exact ⟨n,keep _ _ assigned⟩
  obtain ⟨b,sb,grow,covered,form,_⟩ := fields d (seed.grow keep) all
  have kept := keep.trans grow
  obtain ⟨_,keys,_,allowed⟩ := later b grow
  rw [← Dictionary.entries_kept seed kept cover] at allowed
  obtain ⟨target,aligned,_⟩ := form
  rw [List.map_reverse] at aligned
  have next := WireFrame.extend opened kept valid syntaxOk aligned target allowed
  have complete : b.Covers p.nextView.rows.reverse := by
    simpa [Proposal.nextView] using covered
  obtain ⟨eq,result⟩ := update (front := front) sb complete read next.read
  exact ⟨next.current,eq,result,b,sb,xs,ms,kept,complete,trials,part,same,batch,keys,allowed,next⟩

theorem continue_history {start initial previous f final}
    (read : readLog previous = .ok (p.prior.rows.map Prod.fst))
    (written : Written dir front a seed t review p) (placed : Installed f final p)
    (prior : History start initial previous f) :
    History start initial (bytes front p.prior p.row) final := by
  rw [← written.1]
  exact prior.publish read written.2.1 placed

end Tig.Tx
