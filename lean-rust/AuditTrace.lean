import ScanVisits
import WireOpening

namespace Tig.Scan
open Probe Continuity Numbered.WireFrame Numbered.WireIndex Numbered.Correspondence

def ids (v : View) := unique (v.log.map Event.next)

theorem requested {v : View} {id} (found : id ∈ ids v) :
    seen v.log id = true ∧ Listed (utf8 id) (written (v.rows.map Prod.fst)).reverse ∧
      ∀ f, Closed f (v.rows.map Prod.fst) → TreeBacked f id := by
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp ((unique_exact _).2 id |>.mp found)
  refine ⟨List.any_eq_true.mpr ⟨e,mem,by simp⟩,?_⟩
  obtain ⟨b,inside,rfl⟩ := List.mem_map.mp mem
  have targets (xs) :
      (Numbered.Correspondence.sequence xs).map WireEvent.next = xs.map (fun x => utf8 x.next) := by
    induction xs <;> simp [Numbered.Correspondence.sequence,event, *]
  have present : b.1 ∈ v.rows.map Prod.fst := List.mem_map.mpr ⟨b,List.mem_reverse.mp inside,rfl⟩
  refine ⟨?_,fun _ closed => closed _ present⟩
  rw [Listed,written,List.map_reverse,List.mem_reverse,targets]
  exact List.mem_map.mpr ⟨b.1,List.mem_reverse.mpr present,rfl⟩

variable {dir : UInt32} {v : View} {t : Trace} {e : String}

def Damaged (dir : UInt32) (v : View) (t : Trace) (e : String) :=
  ∃ before id rest cache prior last, ids v = before ++ id::rest ∧
    Listed (utf8 id) (written (v.rows.map Prod.fst)).reverse ∧
    t = prior ++ last ∧ Across dir (visit v) {} before prior cache ∧
    (Decoded dir [] id readSnapshot last (.error e) ∨ ∃ s x y, last = x ++ y ∧
      Decoded dir [] id readSnapshot x (.ok s) ∧ Stopped dir visitBucket cache s.tree y e)

theorem failed_audit (bad : Script.Runs (v.audit.run dir) t (.error e)) : Damaged dir v t e := by
  unfold View.audit at bad
  rcases split_any bad with ⟨_,eq,err⟩ | ⟨_,_,_,_,_,done⟩
  · cases eq
    have stopped : Stopped dir (visit v) {} (ids v) t e := Across.failed .start err
    obtain ⟨before,id,rest,prior,last,cache,keys,rfl,earlier,fail⟩ := stopped
    have present := requested (v := v) (id := id)
      (by rw [keys]; exact List.mem_append_right _ (.head _))
    refine ⟨_,_,_,_,_,_,keys,present.2.1,rfl,earlier,?_⟩
    unfold visit View.root at fail
    rw [if_pos present.1] at fail
    rcases split_any fail with ⟨_,same,lost⟩ | ⟨s,x,y,rfl,read,tail⟩
    · cases same; exact .inl (Probe.decoded lost)
    · exact .inr ⟨s,x,y,rfl,Probe.decoded read,Across.failed .start tail⟩
  · cases done

theorem intact {f} (closed : Closed f (v.rows.map Prod.fst))
    (reads : Available dir f t) (failed : Damaged dir v t e) : False := by
  obtain ⟨_,id,_,_,_,_,keys,_,rfl,prior,fault⟩ := failed
  have present : id ∈ ids v := by rw [keys]; exact List.mem_append_right _ (.head _)
  have tree := (requested present).2.2 _ closed
  rcases fault with bad | ⟨s,x,y,rfl,root,child⟩
  · exact Probe.readable_root bad (reads.split prior.walk bad.walk).2 tree
  · obtain ⟨_,auth,children⟩ := tree
    have tail := (reads.split prior.walk (root.walk.join child.walk)).2
    obtain ⟨left,right⟩ := tail.split root.walk child.walk
    cases root.root left auth
    exact (failed_slots child).2 _ right children

theorem scanned {refs} (ok : Script.Runs (v.audit.run dir) t (.ok refs)) :
    refs = v.refs ∧ ∃ final, Across dir (visit v) {} (ids v) t final ∧
      Valid dir t final ∧ ∀ id ∈ ids v, Root dir t id := by
  refine ⟨(audit ok).1,?_⟩
  unfold View.audit at ok
  obtain ⟨final,x,y,rfl,steps,done⟩ := split_run ok
  cases done
  rw [List.append_nil]
  exact ⟨final,Across.done .start steps,Scan.complete steps⟩

-- Use the same inner lambda as recoverPlan. No assumption about the
-- earlier opening reads is needed for this part of the command.
def answer (v : View) : Probe Bytes := do return jsonObject (← v.audit)

theorem answered {f out} (closed : Closed f (v.rows.map Prod.fst))
    (reads : Available dir f t) (run : Script.Runs ((answer v).run dir) t out) :
    out = .ok (jsonObject v.refs) ∧ ∃ final, Across dir (visit v) {} (ids v) t final ∧
      Valid dir t final ∧ ∀ id ∈ ids v, Root dir t id := by
  unfold answer at run
  rcases split_any run with ⟨_,_,failed⟩ | ⟨refs,x,y,rfl,ok,done⟩
  · exact False.elim (intact closed reads (failed_audit failed))
  · cases done
    obtain ⟨rfl,checked⟩ := scanned ok
    rw [List.append_nil]
    exact ⟨rfl,checked⟩

theorem recovery {out} (run : Script.Runs (recoverPlan.run dir) t out) :
    (∃ e, out = .error e ∧ Numbered.WireCache.Unloaded dir t e) ∨
    ∃ v x y, t = x ++ y ∧ Numbered.WireCache.Loaded dir x v ∧
      ((∃ e, out = .error e ∧ Damaged dir v y e) ∨
        (out = .ok (.answer (jsonObject v.refs)) ∧ ∃ final, Across dir (visit v) {} (ids v) y final ∧
          Valid dir y final ∧ ∀ id ∈ ids v, Root dir y id)) := by
  unfold recoverPlan at run
  rcases split_any run with ⟨_,rfl,failed⟩ | ⟨v,x,y,rfl,openRun,rest⟩
  · exact .inl ⟨_,rfl,Numbered.WireCache.load_failure failed⟩
  refine .inr ⟨v,x,y,rfl,Numbered.WireCache.loaded openRun,?_⟩
  rcases split_any rest with ⟨_,rfl,bad⟩ | ⟨_,_,_,rfl,ok,done⟩
  · rcases split_any bad with ⟨_,eq,fail⟩ | ⟨_,_,_,_,_,impossible⟩
    · cases eq; exact .inl ⟨_,rfl,failed_audit fail⟩
    · cases impossible
  · cases done
    obtain ⟨_,_,_,rfl,scan,body⟩ := split_run ok
    cases body
    obtain ⟨rfl,checked⟩ := scanned scan
    rw [List.append_nil,List.append_nil]
    exact .inr ⟨rfl,checked⟩

end Tig.Scan
