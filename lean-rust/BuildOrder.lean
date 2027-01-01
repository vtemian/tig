import Revision
import CandidateNames
import Preflight
import PatchErrors

namespace Tig.BuildOrder
open PathEffects Numbered

def addBlob (state : Changes × Batch) (p : String × Option Bytes) : Changes × Batch :=
  let raw := p.2.map (tagged "blob")
  let id := raw.map address
  (TwoPass.save state.1 p.1 id 2,state.2 ++ Payloads.objects raw.toList)

theorem expected_sorted {edits : Patch} (ok : Sorted edits) : Sorted (Trial.expected edits) :=
  List.pairwise_map.mpr (ok.imp (fun lt => lt))

-- On a sorted patch the next map insertion lands at the end of the
-- previous prefix. A deletion contributes a change, but no object.
theorem patch_step {edits : Patch} {p} (sorted : Sorted (edits ++ [p])) :
    addBlob (Payloads.compile edits) p = Payloads.compile (edits ++ [p]) := by
  obtain ⟨key,value⟩ := p
  let id := (value.map (tagged "blob")).map address
  have order := expected_sorted sorted
  have old := expected_sorted (List.pairwise_append.mp sorted).1
  have formula : Trial.expected (edits ++ [(key,value)]) =
      Trial.expected edits ++ [(key,id)] := by
    cases value <;> simp [Trial.expected,id]
  rw [formula] at order
  have put : TwoPass.save (Trial.expected edits) key id 2 = Trial.expected edits ++ [(key,id)] := by
    obtain ⟨good,lookup⟩ := TwoPass.saved old key id 2
    apply TwoPass.same_order good order
    rintro ⟨q,v⟩
    constructor
    · intro mem
      have hit := member_lookup (keys good) mem
      rw [lookup] at hit
      split at hit
      · next same =>
        cases hit
        exact List.mem_append_right _ (List.mem_singleton.mpr (by rw [same.1]))
      · exact List.mem_append_left _ (lookup_member hit)
    · intro mem
      apply lookup_member
      rw [lookup]
      rcases List.mem_append.mp mem with prior | last
      · have lt : q < key := (List.pairwise_append.mp order).2.2 _ prior _ (.head _)
        rw [if_neg (fun same => String.ne_of_lt lt same.1)]
        exact member_lookup (keys old) prior
      · cases List.mem_singleton.mp last
        simp
  unfold Payloads.compile
  rw [formula,← put]
  cases value <;> simp [addBlob,id,Trial.blobs,Payloads.objects]

theorem compiled {edits : Patch} (sorted : Sorted edits) :
    edits.foldl addBlob ([],[]) = Payloads.compile edits := by
  rw [← List.reverse_reverse edits] at sorted ⊢
  generalize edits.reverse = rev at sorted ⊢
  induction rev with
  | nil => rfl
  | cons p tail ih =>
    rw [List.reverse_cons] at sorted ⊢
    rw [List.foldl_append,ih (List.pairwise_append.mp sorted).1]
    exact patch_step sorted

theorem parsed {data edits} (ok : parsePatch data = .ok edits) :
    ¬ Patch.Spec.Duplicate data ∧ edits.foldl addBlob ([],[]) = Payloads.compile edits := by
  refine ⟨fun dup => ?_,compiled ((patch_sorted ok).1.imp (fun lt => compareOfLessAndEq_eq_lt.mp lt))⟩
  rw [(Patch.Spec.duplicate_iff _).mpr dup] at ok
  contradiction

-- A builder step receives the already revised, normalized bucket.
-- Retain the exact (tag, entries, ID, bytes) projection for each put.
abbrev Output := String × Entries × String × Bytes

def output (p : String × Entries) : Option Output :=
  if p.2.isEmpty then none else some (p.1,p.2,address (bucket p.2),bucket p.2)

def build (state : Entries × List Output) (p : String × Entries) :=
  (setPath state.1 p.1 (Revision.bucketID p.2),state.2 ++ (output p).toList)

theorem outputs (parts : Dirty) :
    (parts.filterMap output).map (fun p => (p.2.2.1,p.2.2.2)) =
      Payloads.objects (Trial.buckets parts) := by
  unfold Payloads.objects Trial.buckets
  rw [List.map_filterMap,List.map_filterMap]
  congr 1
  funext p
  simp only [output]
  split <;> rfl

theorem staged {dir tree b dirty t final last}
    (saved : Probe.Saved dir tree b dirty t final last) (prior : List Output) :
    dirty.foldl build (tree,prior) = (final,prior ++ dirty.filterMap output) := by
  induction saved generalizing prior with
  | nil => simp
  | erase _ ih =>
    simp [build,output,Revision.bucketID,ih]
  | @put tree b tag items rest checks calls tail key next final last ne children ran more ih =>
    have hash : key = address (bucket items) := (Trial.proposed ran).1
    subst key
    simp [build,output,Revision.bucketID,ne,ih]

theorem build_step {dir tree b prior t mid cache part u final pending}
    (past : Probe.Saved dir tree b prior t mid cache)
    (step : Script.Runs ((saveBucket (mid,cache) part).run dir) u (.ok (final,pending)))
    (out : List Output) :
    (prior ++ [part]).foldl build (tree,out) =
      (final,out ++ prior.filterMap output ++ (output part).toList) ∧
    Probe.Saved dir tree b (prior ++ [part]) (t ++ u) final pending := by
  obtain ⟨tag,items⟩ := part
  have one := Probe.Saved.cons (tag := tag) (items := items) step (Probe.Saved.nil final pending)
  rw [List.append_nil] at one
  have both := Planning.append_saved past one
  refine ⟨?_,both⟩
  rw [staged both,List.filterMap_append,List.append_assoc]
  cases eq : output (tag,items) <;> simp [eq]

theorem expect {dir v name id parse t out e}
    (run : Script.Runs ((View.patch v name id parse).run dir) t out)
    (no : Probe.Precheck v name id = some e) : t = [] ∧ out = .error e := by
  simpa only [Probe.PatchTrace,no] using Probe.patch_trace run

theorem invalid {dir v name id parse t out}
    (run : Script.Runs ((View.patch v name id parse).run dir) t out)
    (noneReady : Payloads.work (parse ()).toOption = none) :
    ∃ e, out = .error e ∧ t = [] := by
  cases h : Probe.Precheck v name id with
  | some e => exact ⟨e,(expect run h).2,(expect run h).1⟩
  | none =>
    cases bad : parse () with
    | ok => rw [bad] at noneReady; contradiction
    | error e =>
      have trace := Probe.patch_trace run
      simp only [Probe.PatchTrace,h,bad] at trace
      exact ⟨e,trace.2,trace.1⟩

theorem bad_patch {dir v name id data t out e}
    (run : Script.Runs ((View.patch v name id (fun _ => parsePatch data)).run dir) t out)
    (ready : Probe.Precheck v name id = none) (bad : parsePatch data = .error e) :
    t = [] ∧ out = .error e ∧ (e = "duplicate patch key" ↔ Patch.Spec.Duplicate data) ∧
      (e = "invalid JSON patch" ∨ e = "duplicate patch key") := by
  have trace := Probe.patch_trace run
  simp only [Probe.PatchTrace,ready,bad] at trace
  refine ⟨trace.1,trace.2,?_,patch_error bad⟩
  rw [← Patch.Spec.duplicate_iff,bad]
  simp

end Tig.BuildOrder
