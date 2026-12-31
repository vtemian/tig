import CodecCases

namespace Tig

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

-- String.splitOnAux is well-founded. Use its recursion equation on the
-- actual CLI literals and reduce each closed branch in the kernel.
theorem labels_valid : labelsOK = true := by
  simp only [labelsOK,List.any_cons,List.any_nil]
  simp (config := { decide := true }) only [validPath,String.splitOn,String.splitOnAux,↓reduceIte]
  all_goals decide

private theorem path_valid : validPath "a/λ" = true := by
  simp (config := { decide := true }) only [validPath,String.splitOn,String.splitOnAux,↓reduceIte]
  all_goals decide

-- Use the symbolic ID theorems instead of evaluating a digest in the
-- prover or trusting a native decision procedure.
theorem codec_ok : codecCheck () = .ok () := by
  let data := tagged "blob" [0,255,17]
  let id := address data
  let key := "a/λ"
  let tag := slot key
  let items := bucket [(key,id)]
  have fit := short_strings key (by decide)
  have digest := address_valid data
  have fits := short_strings id (by rw [address_length]; decide)
  have single := sample_bucket fit path_valid (by decide) digest
  obtain ⟨wrongBlob,empty,wrongRoot⟩ := wrong_shapes [(key,id)] tag
  have shorter := strict_prefixes fit fits tag
  have duplicate := out_of_order fit fits fit (String.lt_irrefl _) tag
  have decreasing := out_of_order fit fits (short_strings "a" (by decide)) (by decide) tag
  obtain ⟨parents,root,extra⟩ := sample_root (slot_valid key) (address_valid items)
  dsimp only [items,tag,key,id,data] at wrongBlob empty wrongRoot single shorter duplicate decreasing parents root extra
  simp only [codecCheck,labels_valid,overlong_rejected,overrun_rejected,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure,
    tag_exact,wrongBlob,empty,wrongRoot,Bool.false_or,single,bne_self_eq_false,shorter,
    duplicate,decreasing,parents,root,extra]
  all_goals rfl

theorem cli_codec {t code} (run : Script.Runs (choose ["check-codec"]) t code) :
    code = 0 ∧ t = [] := by
  rw [choose,codec_ok] at run
  cases run
  exact ⟨rfl,rfl⟩

end Tig
