import Replacement
import Probed
import Renames

namespace Tig.OrderedInstall
open Step Renames

variable {dir tmp fd last : UInt32} {f : Probe.Files} {xs batch : Batch} {t u : Trace}

-- Every item in the consumed prefix supplied its own address and
-- successfully replaced the named file. No claims about later items.
inductive Files (dir : UInt32) : Batch → Trace → Prop where
  | start : Files dir [] []
  | next {key bytes rest t u fd} : address bytes = key →
      (utf8 key ++ [0]).length = 65 → (0 : UInt8) ∉ utf8 key →
      Replacement.Installed dir key bytes t fd → Files dir rest u →
      Files dir ((key,bytes)::rest) (t ++ u)

theorem objects (digest : ∀ p ∈ xs, address p.2 = p.1)
    (done : Completed dir tmp (replacements xs) t last) : Files dir xs t := by
  induction xs generalizing tmp t with
  | nil => cases done; exact .start
  | cons p xs ih =>
    obtain ⟨key,bytes⟩ := p
    have hash : address bytes = key := digest (key,bytes) (.head _)
    have valid := address_valid bytes
    rw [hash] at valid
    obtain ⟨size,clean⟩ := Probe.leaf valid
    obtain ⟨_,_,_,rfl,first,more⟩ :=
      cut (left := replace key bytes) (right := replacements xs) done
    exact .next hash size clean (Replacement.installed first)
      (ih (fun p h => digest p (.tail _ h)) more)

structure Cursor (dir : UInt32) (batch past rest : Batch) (t : Trace) (fd : UInt32) : Prop where
  order : ordered batch = past ++ rest
  run : Completed dir 0 (replacements past) t fd
  written : Files dir past t

theorem initial (dir batch) : Cursor dir batch [] (ordered batch) [] 0 :=
  ⟨rfl,.nil _,.start⟩

private theorem prefix_digest {rest} (fresh : Fresh f batch) (eq : ordered batch = xs ++ rest) :
    ∀ p ∈ xs, address p.2 = p.1 := by
  have perm : (ordered batch).Perm batch := List.mergeSort_perm _ _
  rw [eq] at perm
  exact fun p h => fresh.digest p (perm.mem_iff.mp (List.mem_append_left _ h))

theorem advance {rest key bytes} (fresh : Fresh f batch)
    (before : Cursor dir batch xs ((key,bytes)::rest) t fd)
    (done : Completed dir fd (replace key bytes) u last) :
    Cursor dir batch (xs ++ [(key,bytes)]) rest (t ++ u) last := by
  have eq : ordered batch = (xs ++ [(key,bytes)]) ++ rest := by
    rw [before.order,List.append_assoc]; rfl
  have run : Completed dir 0 (replacements (xs ++ [(key,bytes)])) (t ++ u) last := by
    simpa [replacements] using before.run.join done
  exact ⟨eq,run,objects (prefix_digest fresh eq) run⟩

-- The final sync can fail after every object and the journal are visible.
def Ordered (p : Proposal) (dir : UInt32) (t : Trace) (sync : Reply) :=
  ∃ (before : Trace) (first : Reply) (journal : Trace) (mid last : UInt32),
    t = before ++ (⟨.sync,dir,[]⟩,first)::(journal ++ [(⟨.sync,dir,[]⟩,sync)]) ∧
    Completed dir 0 (objectSteps p.batch) before mid ∧ first.errno = 0 ∧
    Replacement.Installed dir "journal" p.bytes journal last ∧
    ∀ f, Fresh f p.batch → Cursor dir p.batch (ordered p.batch) [] before mid ∧
      image f before = overlay f p.batch ∧ Extends f (image f before)

variable {p : Proposal} {sync : Reply}

theorem visible (done : Recording.FinalSync p dir t sync) : Ordered p dir t sync := by
  obtain ⟨before,last,steps,rfl⟩ := done
  unfold visibleSteps at steps
  rw [List.append_assoc] at steps
  obtain ⟨prefixOps,_,mid,rfl,earlier,rest⟩ := cut steps
  cases rest with
  | @cons _ _ first _ journal _ ok replaced =>
    refine ⟨prefixOps,first,journal,mid,last,by simp [List.append_assoc,request],
      earlier,eq_of_beq ok,Replacement.installed replaced,?_⟩
    intro f fresh
    have eq : ordered p.batch = ordered p.batch ++ [] := by simp
    exact ⟨⟨eq,earlier,objects (prefix_digest fresh eq) earlier⟩,installed_objects fresh earlier⟩

theorem publish {result}
    (h : Script.Runs (Proposal.install p dir) t result) :
    (∃ e, result = .error e ∧ Recording.Stopped p dir t e) ∨
    ∃ r, Ordered p dir t r ∧
      ((r.errno = 0 ∧ result = .ok ()) ∨
       (r.errno ≠ 0 ∧ result = .error "uncertain commit, inspect history")) := by
  rcases Recording.finished h with ⟨e,eq,stopped⟩ | ⟨r,done,eq⟩
  · exact .inl ⟨e,by cases result <;> simp_all [Except.map],stopped⟩
  · refine .inr ⟨r,visible done,?_⟩
    by_cases ok : r.errno = 0
    · exact .inl ⟨ok,by cases result <;> simp_all [Except.map,Recording.report]⟩
    · exact .inr ⟨ok,by cases result <;> simp_all [Except.map,Recording.report,Recording.barrier,reason]⟩

theorem persist (h : Script.Runs (Proposal.install p dir) t (.ok ())) :
    ∃ sync, Ordered p dir t sync ∧ sync.errno = 0 := by
  rcases publish h with ⟨_,bad,_⟩ | ⟨r,done,⟨ok,_⟩ | ⟨_,bad⟩⟩
  · contradiction
  · exact ⟨r,done,ok⟩
  · contradiction

theorem receipt {bytes} (h : Script.Runs (finish dir (.ok (.publish p))) t (.ok bytes)) :
    bytes = idLine p.row.next ∧ ∃ sync, Ordered p dir t sync ∧ sync.errno = 0 := by
  obtain ⟨reply,r,final,ok⟩ := Recording.acknowledged h
  exact ⟨reply,r,visible final,ok⟩

end Tig.OrderedInstall
