module

public import SquarePacking.CubePacking.GridCover
public import SquarePacking.CubePacking.SixFace
public import SquarePacking.Finite.SixDeletions

/-! # Seven deletions from a cubic grid

The half-strip transfer works from side nine. The weighted-plane covers
at sides five through eight give a separate extension of the interval.
-/

@[expose] public section

namespace SquarePacking.CubePacking

open SquarePacking.Finite.SixDeletions

/-- The side-nine endpoint uses only the half-strip replay and the 75-square certificate. -/
theorem minimumSide_722 (half : SixFace.Replay .halfStrip)
    (h : nine.Certified ∨ nineCross.Certified) : minimumSide 722 = 9 :=
  minimumSide_cube_sub_succ_of_planar half (by decide : 2 ≤ 9) (by decide : 2 ≤ 6)
    (by decide) (SquarePacking.Finite.minimumSide_75 h)

theorem minimumSide_seven_deletions (half : SixFace.Replay .halfStrip)
    (h : Uniform) (small : FiniteChecks) {k : ℕ} (hk : 9 ≤ k) :
    minimumSide (k ^ 3 - 7) = k :=
  minimumSide_cube_sub_succ_of_planar half (by omega) (by decide : 2 ≤ 6)
    ((show 6 ≤ k by omega).trans (Nat.le_pow (by decide : 0 < 2)))
    (SquarePacking.Finite.minimumSide_six_deletions h small hk)

theorem minimumSide_seven_deletions_interval (half : SixFace.Replay .halfStrip)
    (h : Uniform) (small : FiniteChecks) {k n : ℕ} (hk : 9 ≤ k)
    (lo : k ^ 3 - 7 ≤ n) (hi : n ≤ k ^ 3) : minimumSide n = k :=
  le_antisymm ((minimumSide_mono hi).trans_eq (minimumSide_cube k))
    ((minimumSide_seven_deletions half h small hk).symm.le.trans (minimumSide_mono lo))

private theorem eight_le_of_seven_deletions {k : ℕ} (hk : 5 ≤ k)
    (endpoint : minimumSide (k ^ 3 - 7) = k) : 8 ≤ packingDeficiency k := by
  have h7 : 7 ≤ k ^ 3 := (by decide : 7 ≤ 5 ^ 3).trans (Nat.pow_le_pow_left hk 3)
  rw [packingDeficiency_eq_cStar_add_one (by omega)]
  exact Nat.succ_le_succ ((le_cStar_iff (by omega) h7).mpr endpoint)

theorem eight_le_packingDeficiency (half : SixFace.Replay .halfStrip)
    (h : Uniform) (small : FiniteChecks) {k : ℕ} (hk : 9 ≤ k) :
    8 ≤ packingDeficiency k :=
  eight_le_of_seven_deletions (by omega) (minimumSide_seven_deletions half h small hk)

open GridPlanes

/-- These four plane tables start at 118, 209, 335 and 504 cubes respectively. -/
def GridPlanes.CoversFiveToEight : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 8 → Covered k (initialBox k)

theorem minimumSide_seven_deletions_interval_of_five (half : SixFace.Replay .halfStrip)
    (h : Uniform) (small : FiniteChecks) (planes : CoversFiveToEight)
    {k n : ℕ} (hk : 5 ≤ k) (lo : k ^ 3 - 7 ≤ n) (hi : n ≤ k ^ 3) : minimumSide n = k := by
  rcases le_or_gt k 8 with hk8 | hk9
  · have start : firstCount k ≤ k ^ 3 - 7 := by interval_cases k <;> decide
    exact minimumSide_eq_of_cover (by omega) hk8 (start.trans lo) hi (planes k hk hk8)
  · exact minimumSide_seven_deletions_interval half h small hk9 lo hi

theorem eight_le_packingDeficiency_of_five (half : SixFace.Replay .halfStrip)
    (h : Uniform) (small : FiniteChecks) (planes : CoversFiveToEight)
    {k : ℕ} (hk : 5 ≤ k) : 8 ≤ packingDeficiency k :=
  eight_le_of_seven_deletions hk
    (minimumSide_seven_deletions_interval_of_five half h small planes hk le_rfl (Nat.sub_le ..))

end SquarePacking.CubePacking
