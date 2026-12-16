module

public import SquarePacking.CubePacking.SixFace
public import SquarePacking.Finite.SixDeletions

/-! # Seven deletions from a cubic grid via the half-strip transfer -/

@[expose] public section

namespace SquarePacking.CubePacking

open SquarePacking.Finite.SixDeletions

theorem minimumSide_seven_deletions (half : SixFace.Replay .halfStrip)
    (h : Uniform) (small : FiniteChecks) {k : ℕ} (hk : 10 ≤ k) :
    minimumSide (k ^ 3 - 7) = k :=
  minimumSide_cube_sub_succ_of_planar half (by omega) (by decide : 2 ≤ 6)
    ((show 6 ≤ k by omega).trans (Nat.le_pow (by decide : 0 < 2)))
    (SquarePacking.Finite.minimumSide_six_deletions h small hk)

theorem minimumSide_seven_deletions_interval (half : SixFace.Replay .halfStrip)
    (h : Uniform) (small : FiniteChecks) {k n : ℕ} (hk : 10 ≤ k)
    (lo : k ^ 3 - 7 ≤ n) (hi : n ≤ k ^ 3) : minimumSide n = k :=
  le_antisymm ((minimumSide_mono hi).trans_eq (minimumSide_cube k))
    ((minimumSide_seven_deletions half h small hk).symm.le.trans (minimumSide_mono lo))

theorem eight_le_packingDeficiency (half : SixFace.Replay .halfStrip)
    (h : Uniform) (small : FiniteChecks) {k : ℕ} (hk : 10 ≤ k) :
    8 ≤ packingDeficiency k := by
  have h7 : 7 ≤ k ^ 3 := (show 7 ≤ k by omega).trans (Nat.le_pow (by decide : 0 < 3))
  rw [packingDeficiency_eq_cStar_add_one (by omega)]
  exact Nat.succ_le_succ ((le_cStar_iff (by omega) h7).mpr
    (minimumSide_seven_deletions half h small hk))

end SquarePacking.CubePacking
