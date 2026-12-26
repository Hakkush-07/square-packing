module

public import SquarePacking.CubePacking.SixFace
public import SquarePacking.Finite.SevenDeletions

/-! # Nine deletions from a cubic grid

The seven-deletion square theorem uses the local cases at 11–14 and
the cited results of de Winter at 15–18 and Vachharajani from 19 onward.
-/

@[expose] public section

namespace SquarePacking.CubePacking

variable (half : SixFace.Replay .halfStrip) (checks : Finite.SevenDeletions.ExactChecks)
    (middle : ∀ k : ℕ, 15 ≤ k → k ≤ 18 → SquarePacking.minimumSide (k ^ 2 - 7) = k)
    (large : ∀ k : ℕ, 19 ≤ k → SquarePacking.minimumSide (k ^ 2 - 7) = k)

include half checks middle large

theorem nine_le_cStar {k : ℕ} (hk : 11 ≤ k) : 9 ≤ cStar k :=
  nine_le_cStar_of_planar_seven half (by omega)
    (Finite.minimumSide_seven_deletions_of_eleven checks middle large hk)

theorem minimumSide_nine_deletions_interval {k n : ℕ} (hk : 11 ≤ k)
    (lo : k ^ 3 - 9 ≤ n) (hi : n ≤ k ^ 3) : minimumSide n = k :=
  minimumSide_interval_of_le_cStar (by omega) (nine_le_cStar half checks middle large hk) lo hi

theorem minimumSide_nine_deletions {k : ℕ} (hk : 11 ≤ k) : minimumSide (k ^ 3 - 9) = k :=
  minimumSide_nine_deletions_interval half checks middle large hk le_rfl (Nat.sub_le ..)

theorem ten_le_packingDeficiency {k : ℕ} (hk : 11 ≤ k) : 10 ≤ packingDeficiency k := by
  rw [packingDeficiency_eq_cStar_add_one (by omega)]
  exact Nat.succ_le_succ (nine_le_cStar half checks middle large hk)

end SquarePacking.CubePacking
