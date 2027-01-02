import InitReceipt
import WireMaps

namespace Tig.Tx
open Numbered

variable {dir : UInt32} {load ops work t rest : Trace} {p : Proposal}
  {a b : Dictionary} {seed : a.Seeded} {sb : b.Seeded} {ids : List Nat} {front : Bytes}
  {name id path : String} {c : Command} {data : Bytes}

-- Absence in the option-valued map is stronger than observing an empty
-- string from a lookup with an empty default.
theorem branch_absent
    (ok : Success (.branch name id) path t dir [] p.prior load work ops a seed ids front p)
    (yes : Publication.Approved dir p.prior [] (BranchDecision.row name id) none work p)
    (fixed : Fixed dir front a seed work work p [] [] b sb) :
    (WireMaps.refs (Existing.events p.prior).reverse)[utf8 name]? = none ∧
    p.prior.refs.lookup name = none := by
  obtain ⟨_,_,_,_,_,opened,_⟩ := ok
  have actual := Correspondence.actual seed opened.old.1
  have good := (audit_exact (a.index seed) _).trans p.prior.checked
  have alive : (cursor (entries (a.index seed) p.prior.rows.reverse)).1 ≠ 0 := by
    obtain ⟨_,_,_,_,_,read,_⟩ := opened.loaded
    rw [Log.sequence good]
    have ne := (LogCodec.anchored read).1
    cases eq : p.prior.rows.reverse with
    | nil => simp at eq; simp [eq] at ne
    | cons => simp [entries]
  have fields := fixed.review.2.1
  rw [yes.2.2.1] at fields
  have absent := (WireMaps.branch_source (name := utf8 name) (id := utf8 id)
    seed actual good alive fixed.keep fields.name fields.expected fields.next fixed.permit).1
  refine ⟨absent,?_⟩
  rw [WireMaps.view] at absent
  simpa using absent

private theorem last_call {w v calls q r}
    (issued : Script.Issuances w (t ++ [(q,r)]) calls v) :
    ∃ before out u, calls = before ++ [out] ∧
      Script.Issuances w t before u ∧ Script.Issued q u out r v := by
  induction t generalizing w calls with
  | nil =>
    cases issued with
    | next last tail =>
      cases tail
      exact ⟨[],_,_,rfl,.nil _,last⟩
  | cons pair t ih =>
    cases issued with
    | next first tail =>
      obtain ⟨bs,_,_,rfl,prior,out⟩ := ih tail
      exact ⟨_::bs,_,_,rfl,.next first prior,out⟩

def DeliveredID (w : IO.RealWorld) (t : Trace) (v : IO.RealWorld) (id : String) :=
  ∃ pre r before out u, t = pre ++ [(⟨.write,1,idLine id⟩,r)] ∧ Reply.errno r = 0 ∧
    Script.Issuances w pre before u ∧ Script.Issued ⟨.write,1,idLine id⟩ u out r v ∧
    ∀ prior, Transfer.bytesOut (prior ++ out) = Transfer.bytesOut prior ++ idLine id

-- At the actual entry point the last logical write has a realized
-- transfer, including its world boundary and exact appended bytes.
theorem Receipt.output {w v calls} (h : Receipt dir p ops rest)
    (issued : Script.Issuances w (t ++ rest) calls v) :
    DeliveredID w (t ++ rest) v p.row.next := by
  obtain ⟨_,first,journal,_,sync,closed,out,rfl,_,_,_,_,good,sent⟩ := h
  let pre := t ++ (ops ++ (⟨.sync,dir,[]⟩,first)::(journal ++
    [(⟨.sync,dir,[]⟩,sync),(⟨.close,dir,[]⟩,closed)]))
  have eq : t ++ (ops ++ (⟨.sync,dir,[]⟩,first)::(journal ++
      [(⟨.sync,dir,[]⟩,sync),(⟨.close,dir,[]⟩,closed),(⟨.write,1,idLine p.row.next⟩,out)])) =
      pre ++ [(⟨.write,1,idLine p.row.next⟩,out)] := by simp [pre,List.append_assoc]
  rw [eq] at issued
  obtain ⟨_,_,_,_,earlier,actual⟩ := last_call issued
  exact ⟨pre,out,_,_,_,eq,good,earlier,actual,(sent _ _ _ actual).1 good⟩

theorem Success.output {w v calls prior}
    (ok : Success c path t dir data prior load work ops a seed ids front p)
    (issued : Script.Issuances w t calls v) : DeliveredID w t v p.row.next := by
  obtain ⟨_,_,_,rfl,_,_,sent⟩ := ok
  exact sent.output issued

end Tig.Tx
