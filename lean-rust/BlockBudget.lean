import Lean
import Stream

namespace Tig.Packed
open SHA

-- Fold the same unpadded message on either side of the block boundary.
-- The fold carries only the used prefix of the 64-byte buffer.
theorem absorb_block (s : State) (block tail : Bytes) (size : block.length = 64) :
    (block ++ tail).foldl (pushByte compress) (s,[]) =
      tail.foldl (pushByte compress) (compress s block,[]) := by
  rw [← blocks_stream,blocks]
  have take : (block ++ tail).take 64 = block := List.take_left' size
  have full : ((block ++ tail).take 64).length = 64 := by rw [take,size]
  rw [dif_pos full,take,List.drop_left' size,blocks_stream]

def Budget (a : ByteArray) (i fuel : Nat) (s : State) :=
  i ≤ a.size ∧ (suffix a i).length ≤ fuel ∧
  (suffix a i).foldl (pushByte compress) (s,[]) =
    (unpack a).foldl (pushByte compress) (iv,[])

theorem initial_budget (a : ByteArray) : Budget a 0 a.size iv := by
  simp [Budget,suffix]

local elab "actualBlock" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Stream `Tig.Packed.blockAt)

theorem budget_preserved {a i n s} (ok : Budget a i (n+1) s) (full : i+64 ≤ a.size) :
    Budget a (i+64) n (actualBlock a i full s) ∧ (suffix a (i+64)).length < (suffix a i).length := by
  obtain ⟨le,room,unchanged⟩ := ok
  have enough : 64 ≤ (suffix a i).length := by rw [suffix,List.length_drop,length]; omega
  have size : ((suffix a i).take 64).length = 64 := by rw [List.length_take]; omega
  have tail : suffix a (i+64) = (suffix a i).drop 64 := by rw [suffix,suffix,List.drop_drop]
  have shorter : (suffix a (i+64)).length < (suffix a i).length := by
    rw [tail,List.length_drop]
    omega
  refine ⟨⟨full,by omega,?_⟩,shorter⟩
  rw [block_exact,tail,← absorb_block s _ _ size,List.take_append_drop]
  exact unchanged

theorem exhausted {a i s} (ok : Budget a i 0 s) :
    suffix a i = [] ∧ (unpack a).foldl (pushByte compress) (iv,[]) = (s,[]) := by
  obtain ⟨_,none,eq⟩ := ok
  have empty : suffix a i = [] := List.length_eq_zero_iff.mp (by omega)
  rw [empty] at eq
  exact ⟨empty,eq.symm⟩

end Tig.Packed
