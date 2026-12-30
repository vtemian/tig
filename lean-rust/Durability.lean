import Reopen
import Transaction

namespace Tig

-- Projection of the directory on the journal. An unsuccessful directory
-- sync may leave a visible rename that was not previously acknowledged.
structure Image where
  durable : Journal
  live : Journal

def Image.crash (i : Image) (survives : Bool) :=
  if survives then i.live else i.durable

def effect (p : Proposal) (i : Image) : Step → Image
  | .barrier _ => ⟨i.live,i.live⟩
  | .rename leaf => if leaf = "journal" then ⟨i.durable,p.event :: p.prior.log⟩ else i
  | _ => i

def installed (p : Proposal) := p.event :: p.prior.log

def ObjectsOnly (steps : List Step) : Prop :=
  ∀ s ∈ steps, match s with
    | .barrier _ => False
    | .rename key => key ≠ "journal"
    | _ => True

def Separate (batch : Batch) := ∀ file ∈ batch, file.1 ≠ "journal"

def objectSteps (batch : Batch) :=
  (batch.mergeSort (fun a b => a.1 ≤ b.1)).flatMap (fun x => Step.replace x.1 x.2)

theorem objects_only {batch : Batch} (sep : Separate batch) :
    ObjectsOnly (objectSteps batch) := by
  intro s mem
  obtain ⟨file,inside,use⟩ := List.mem_flatMap.mp mem
  have diff := sep file (List.mem_mergeSort.mp inside)
  simp [Step.replace] at use
  rcases use with rfl | rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact diff

theorem unchanged {ss} (h : ObjectsOnly ss) (i : Image) (p : Proposal) :
    ss.foldl (effect p) i = i := by
  induction ss with
  | nil => rfl
  | cons s tail ih =>
    have head := h s (by simp)
    have one : effect p i s = i := by
      cases s <;> simp_all [effect]
    rw [List.foldl_cons, one]
    exact ih fun t mem => h t (List.mem_cons_of_mem _ mem)

def phases (p : Proposal) (i result : Image) :=
  result = i ∨ result = ⟨i.live,i.live⟩ ∨ result = ⟨i.live,installed p⟩ ∨
    result = ⟨installed p,installed p⟩

-- A cut before a syscall and a cut just after it are both prefixes.
theorem classify (p : Proposal) (i : Image) (sep : Separate p.batch)
    {pre : List Step} (h : pre <+: Step.program p.batch p.bytes) :
    phases p i (pre.foldl (effect p) i) := by
  let final : List Step := [.barrier "object directory sync failed"] ++
    Step.replace "journal" p.bytes ++ [.barrier "uncertain commit, inspect history"]
  have all : pre <+: objectSteps p.batch ++ final := by
    simpa [objectSteps,final,Step.program,List.append_assoc] using h
  rcases List.prefix_or_prefix_of_prefix all (List.prefix_append _ _) with before | after
  · exact .inl (unchanged (fun s mem => objects_only sep s (before.subset mem)) i p)
  · obtain ⟨rest,eq⟩ := after
    rw [← eq, List.foldl_append, unchanged (objects_only sep)]
    rw [← eq] at all
    have remain : rest <+: final := by
      obtain ⟨suffix,a⟩ := all
      exact ⟨suffix,List.append_cancel_left (by rw [← List.append_assoc]; exact a)⟩
    simp [final,Step.replace,List.prefix_cons_iff] at remain
    unfold phases
    rcases remain with rfl | ⟨_,rfl,rfl | ⟨_,rfl,rfl | ⟨_,rfl,rfl | ⟨_,rfl,rfl |
      ⟨_,rfl,rfl | ⟨_,rfl,rfl | ⟨_,rfl,rfl | ⟨_,rfl,rfl⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [effect,installed]

theorem acknowledged_image {p : Proposal} (sep : Separate p.batch)
    {dir t bytes} (h : Script.Runs (finish dir (.ok (.publish p))) t (.ok bytes)) (i : Image) :
    bytes = idLine p.row.next ∧ ∃ fd, Step.Completed dir 0 (Step.program p.batch p.bytes) t fd ∧
      (Step.program p.batch p.bytes).foldl (effect p) i = ⟨installed p,installed p⟩ := by
  obtain ⟨out,fd,done⟩ := receipt_trace h
  refine ⟨out,fd,done,?_⟩
  change ((objectSteps p.batch ++ [Step.barrier "object directory sync failed"]) ++
      Step.replace "journal" p.bytes ++ [Step.barrier "uncertain commit, inspect history"]).foldl
      (effect p) i = _
  rw [List.foldl_append,List.foldl_append,List.foldl_append,unchanged (objects_only sep)]
  simp [effect,Step.replace,installed]

theorem interrupted_image {p : Proposal} (sep : Separate p.batch)
    {dir t e} (h : Script.Runs (p.install dir) t (.error e)) (i : Image) :
    ∃ steps fd before, before <+: t ∧ Step.Completed dir 0 steps before fd ∧
      phases p i (steps.foldl (effect p) i) := by
  obtain ⟨pre,s,rest,before,fd,r,tail,eq,done,trace,_⟩ := Step.interrupted h
  exact ⟨pre,fd,before,⟨_,trace.symm⟩,done,classify p i sep ⟨s::rest,eq.symm⟩⟩

theorem Runs.trans {a b c} (ab : Runs a b) (bc : Runs b c) : Runs a c := by
  induction bc with
  | stop => exact ab
  | step _ e g phase disk ih => exact .step ih e g phase disk

def Keeps (ack : Journal) (i : Image) := Runs ack i.durable ∧ Runs ack i.live

theorem keeps_after {ack} {i j : Image} {p : Proposal} (old : Keeps ack i) (current : i.live = p.prior.log)
    (phase : phases p i j) : Keeps ack j := by
  have next : Runs ack (installed p) := by
    have live := old.2
    rw [current] at live
    have endRun := Runs.step live p.event p.guardID .synced true
    rw [receipt (e := p.event) p.allowed] at endRun
    exact endRun
  rcases phase with rfl | rfl | rfl | rfl
  · exact old
  · exact ⟨old.2,old.2⟩
  · exact ⟨old.2,next⟩
  · exact ⟨next,next⟩

-- Arbitrary finite traces of interrupted attempts, later writers that
-- encounter the visible version, and restarts choosing either version.
inductive Sessions : Image → Image → Prop where
  | stop (i) : Sessions i i
  | cut {start i : Image} {p : Proposal} {pre : List Step} : Sessions start i → i.live = p.prior.log → Separate p.batch →
      pre <+: Step.program p.batch p.bytes → Sessions start (pre.foldl (effect p) i)
  | crash {start i} (survives : Bool) : Sessions start i →
      Sessions start ⟨i.crash survives,i.crash survives⟩

theorem continuous {start i ack} (runs : Sessions start i) (old : Keeps ack start) :
    Keeps ack i := by
  induction runs with
  | stop => exact old
  | cut _ live sep pre ih => exact keeps_after ih live (classify _ _ sep pre)
  | crash survives _ ih =>
    cases survives
    · exact ⟨ih.1,ih.1⟩
    · exact ⟨ih.2,ih.2⟩

theorem no_lost_receipt {p : Proposal} {dir t bytes i start}
    (h : Script.Runs (finish dir (.ok (.publish p))) t (.ok bytes))
    (sep : Separate p.batch)
    (later : Sessions ((Step.program p.batch p.bytes).foldl (effect p) start) i) (survives : Bool) :
    bytes = idLine p.row.next ∧ p.event ∈ i.crash survives ∧
    ∃ tip, recover (i.crash survives) p.row.name = some (some tip) ∧
      Chain (i.crash survives) p.row.next tip := by
  obtain ⟨out,_,_,synced⟩ := acknowledged_image sep h start
  rw [synced] at later
  have after := continuous later (ack := installed p) ⟨.stop _,.stop _⟩
  refine ⟨out, p.retained (disk := survives) ?_⟩
  rw [receipt (e := p.event) p.allowed]
  cases survives
  · exact after.1
  · exact after.2

end Tig
