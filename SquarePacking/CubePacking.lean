module

public import SquarePacking.CubePacking.Dichotomy
public import SquarePacking.CubePacking.SmallBox
public import SquarePacking.CubePacking.StrongTransfer
public import SquarePacking.CubePacking.TwentyTwo
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Transfer of the planar deletion threshold to cubes

The finite transfer at integer sides at least two gives the three-eighths lower bound for cubes.
-/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.CubePacking

/-- The exact transfer for all integer sides at least two, given the single-cube dichotomy. -/
theorem cStar_transfer_of_dichotomy (H : BoundaryDichotomy) {k : ℕ} (hk : 2 ≤ k) :
    (2 * SquarePacking.cStar k + 3) / 3 ≤ cStar k := by
  rcases eq_or_lt_of_le hk with rfl | h
  · exact cStar_transfer_two
  · exact cStar_transfer_of_local h (H.localEstimates h)

/-- The exact planar-to-cubic deletion bound. Natural-number division takes the floor. -/
theorem cStar_transfer {k : ℕ} (hk : 2 ≤ k) :
    (2 * SquarePacking.cStar k + 3) / 3 ≤ cStar k :=
  cStar_transfer_of_dichotomy boundaryDichotomy hk

/-- The already formalized planar three-eighths theorem needs only the eventual transfer
inequality to give the corresponding cube exponent. -/
theorem three_eighths_of_transfer
    (h : ∀ᶠ k : ℕ in atTop, (2 * SquarePacking.cStar k + 3) / 3 ≤ cStar k) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (3 / 8 : ℝ) ≤ (cStar k : ℝ) := by
  obtain ⟨c, hc, hp⟩ := SquarePacking.Deficiency.cStar_three_eighths
  refine ⟨2 * c / 3, by positivity, ?_⟩
  filter_upwards [h, hp] with k hk hplanar
  have hnat : 2 * SquarePacking.cStar k ≤ 3 * cStar k := by omega
  have hreal : (2 : ℝ) * SquarePacking.cStar k ≤ 3 * cStar k := by exact_mod_cast hnat
  linarith

/-- The cubic deletion threshold grows at least as a positive constant times `k^(3/8)`. -/
theorem cStar_three_eighths :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (3 / 8 : ℝ) ≤ (cStar k : ℝ) :=
  three_eighths_of_transfer ((eventually_ge_atTop 2).mono fun _ hk => cStar_transfer hk)

/-- Removing any fixed number of cubes still requires the full side for all large grids. -/
theorem minimumSide_cube_sub_eventually (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, minimumSide (k ^ 3 - j) = k := by
  obtain ⟨c, hc, hbound⟩ := cStar_three_eighths
  have hgrowth : Tendsto (fun k : ℕ => c * (k : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (j + 1), hgrowth.eventually_ge_atTop (j : ℝ), hbound]
    with k hk hj hbound'
  have hjk : j ≤ k ^ 3 := (show j ≤ k by omega).trans (Nat.le_pow (by decide : 0 < 3))
  apply (le_cStar_iff (by omega) hjk).mp
  exact_mod_cast hj.trans hbound'

/-- The planar three-deletion equality transfers at the same side length. -/
theorem minimumSide_cube_sub_three_of_planar {k : ℕ} (hk : 3 ≤ k)
    (hplanar : SquarePacking.minimumSide (k ^ 2 - 3) = k) : minimumSide (k ^ 3 - 3) = k := by
  have h₂ : 3 ≤ SquarePacking.cStar k :=
    Nat.le_findGreatest (hk.trans (Nat.le_pow (by decide : 0 < 2))) hplanar
  have h₃ := cStar_transfer (k := k) (by omega)
  apply (le_cStar_iff (by omega) (hk.trans (Nat.le_pow (by decide : 0 < 3)))).mp
  omega

end SquarePacking.CubePacking
