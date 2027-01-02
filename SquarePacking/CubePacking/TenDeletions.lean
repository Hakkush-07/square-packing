module

public import SquarePacking.CubePacking.SixFace
public import SquarePacking.Finite.EightDeletions

/-! # Ten deletions from a cubic grid

The planar theorem combines the five local certificates at sides 17–21 with
cited results at 13–16, 22, 23 and from 24 onward. The only additional input is
the half-strip replay. For one side, use `minimumSide_cube_sub_ten_of_planar`.
-/

@[expose] public section

namespace SquarePacking.CubePacking

variable (half : SixFace.Replay .halfStrip)
    (checks : Finite.EightDeletions.ExactChecks) (cited : Finite.EightDeletions.Cited)

include half checks cited

theorem ten_le_cStar {k : ℕ} (hk : 13 ≤ k) : 10 ≤ cStar k :=
  ten_le_cStar_of_planar_eight half (by omega)
    (Finite.minimumSide_eight_deletions checks cited hk)

theorem minimumSide_ten_deletions_interval {k n : ℕ} (hk : 13 ≤ k)
    (lo : k ^ 3 - 10 ≤ n) (hi : n ≤ k ^ 3) : minimumSide n = k :=
  minimumSide_interval_of_le_cStar (by omega) (ten_le_cStar half checks cited hk) lo hi

theorem minimumSide_ten_deletions {k : ℕ} (hk : 13 ≤ k) : minimumSide (k ^ 3 - 10) = k :=
  minimumSide_ten_deletions_interval half checks cited hk le_rfl (Nat.sub_le ..)

theorem eleven_le_packingDeficiency {k : ℕ} (hk : 13 ≤ k) : 11 ≤ packingDeficiency k := by
  rw [packingDeficiency_eq_cStar_add_one (by omega)]
  exact Nat.succ_le_succ (ten_le_cStar half checks cited hk)

end SquarePacking.CubePacking
