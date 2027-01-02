import Journal

namespace Tig

theorem little_inverse (xs : Bytes) : little xs.length (number xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have small : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, number, little]
    rw [show (b.toNat + 256 * number bs) / 256 = number bs by omega, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    omega

theorem text_inverse {xs rest : Bytes} {s : String} (ok : text xs = .ok (s,rest)) :
    xs = frame s ++ rest := by
  obtain ⟨parts,size,num⟩ := text_consumed ok
  have inv := little_inverse (xs.take 8)
  rw [size,num] at inv
  unfold frame field
  rw [inv]
  exact parts

end Tig
