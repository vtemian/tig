import Unicode

namespace Tig

private theorem not_ok {α} {r : Result α} (no : ∀ a, r ≠ .ok a) : r.isOk = false := by
  cases r
  · rfl
  · exact False.elim (no _ rfl)

theorem overlong_rejected : (text (field [0xc0,0x80])).isOk = false := by
  have split : splitField (field [192,128]) = .ok ([192,128],[]) := rfl
  have invalid : string? [192,128] = none := Encoding.overlong
  simp only [text,split,invalid]
  rfl

theorem overrun_rejected : (splitField (List.replicate 8 255)).isOk = false := by decide

set_option maxRecDepth 4096 in
theorem slot_valid (path : String) : hexWord 2 (slot path) = true := by
  have small : ∀ i : Fin 256, hexWord 2 (String.mk (byteHex i.val.toUInt8)) = true := by decide
  unfold slot
  generalize (SHA.digest path.toUTF8.data.toList).headD 0 = b
  simpa using small ⟨b.toNat,b.toNat_lt⟩

private theorem nonempty {n s} (valid : hexWord (n+1) s = true) : s.isEmpty = false := by
  have length : s.length = n+1 := eq_of_beq (Bool.and_eq_true_iff.mp valid).1
  apply Bool.eq_false_iff.mpr
  intro empty
  rw [empty_expected empty] at length
  change 0 = n+1 at length
  contradiction

theorem wrong_shapes (items : Entries) (tag : String) :
    (strip "blob" (bucket items)).isOk = false ∧
    (readBucket (bucket []) tag).isOk = false ∧
    (readSnapshot (bucket items)).isOk = false := by
  refine ⟨not_ok ?_,not_ok ?_,not_ok ?_⟩
  · intro xs parsed
    have impossible := congrArg (List.take 2) (tag_sound parsed)
    exact (by decide : ([98,117] : Bytes) ≠ [98,108]) impossible
  · intro xs parsed
    obtain ⟨body,tagged,h⟩ := result_step parsed
    rw [bucket,pairs,tag_exact] at tagged
    cases tagged
    obtain ⟨entries,decoded,h⟩ := result_step h
    cases decoded
    cases h
  · intro s parsed
    obtain ⟨xs,tagged,_⟩ := result_step parsed
    have impossible := congrArg (List.take 1) (tag_sound tagged)
    exact (by decide : ([98] : Bytes) ≠ [115]) impossible

theorem strict_prefixes {k v} (key : Fits k) (value : Fits v) (tag : String) :
    (List.range (bucket [(k,v)]).length).any
      (fun n => (readBucket ((bucket [(k,v)]).take n) tag).isOk) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨n,inside,ok⟩ := List.any_eq_true.mp yes
  have no := not_ok (r := readBucket ((bucket [(k,v)]).take n) tag)
    (fun _ => truncated key value (List.mem_range.mp inside))
  simp [no] at ok

theorem out_of_order {k v next} (key : Fits k) (value : Fits v) (other : Fits next)
    (bad : ¬ k < next) (tag : String) :
    (readBucket (bucket [(k,v)] ++ pairs [(next,v)]) tag).isOk = false := by
  have append : bucket [(k,v)] ++ pairs [(next,v)] = bucket [(k,v),(next,v)] := by
    simp [bucket,pairs,tagged]
  rw [append]
  exact not_ok fun _ => unordered key value other value bad

theorem sample_bucket {k v} (key : Fits k) (path : validPath k = true) (positive : "" < k)
    (id : hexWord 64 v = true) :
    readBucket (bucket [(k,v)]) (slot k) = .ok [(k,v)] := by
  have fits := short_strings v (by rw [eq_of_beq (Bool.and_eq_true_iff.mp id).1]; decide)
  exact bucket_exact ⟨key,fits,by simp [entryCheck,positive,path,id],trivial⟩ rfl (by simp)

theorem sample_root {k v} (tag : hexWord 2 k = true) (id : hexWord 64 v = true) :
    let root : Snapshot := ⟨v,"",[(k,v)]⟩
    (readSnapshot (snapshot ⟨"",v,[]⟩)).isOk = false ∧
    readSnapshot (snapshot root) = .ok root ∧ (readSnapshot (snapshot root ++ [0])).isOk = false := by
  have blank := short_strings "" (by decide)
  have value := short_strings v (by rw [eq_of_beq (Bool.and_eq_true_iff.mp id).1]; decide)
  have key := short_strings k (by rw [eq_of_beq (Bool.and_eq_true_iff.mp tag).1]; decide)
  have lt : "" < k := by
    have present := nonempty tag
    cases k with
    | mk data => cases data <;> first | contradiction | exact List.Lex.nil
  refine ⟨?_,?_,not_ok fun _ => trailing value blank key value⟩
  · rw [missing_first blank value (nonempty id)]
    rfl
  · exact snapshot_exact _ value blank (by simp [parentsOK,id,show "".isEmpty = true from by decide])
      ⟨key,value,by simp [entryCheck,lt,tag,id],trivial⟩

end Tig
