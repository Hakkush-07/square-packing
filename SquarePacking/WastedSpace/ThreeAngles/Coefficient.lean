module

public import SquarePacking.WastedSpace.ThreeAngles.Upper
public import SquarePacking.WastedSpace.FourAngles.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of using one common positive tilt

Both leading coefficients have the same dependence on the fractional part.
Raising their ratio to the fifth power removes all radicals.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.ThreeAngles

open Real

theorem coefficient_eq {r : ℝ} (hu : r < 1) :
    coefficientAt r = (32 / 27 : ℝ) ^ (1 / 5 : ℝ) * FourAngles.coefficientAt r := by
  have d := sub_pos.mpr hu
  have same : scaleFactor (1 - r) ^ 2 =
      32 / 27 * FourAngles.scaleFactor (1 - r) ^ 2 := by
    unfold scaleFactor FourAngles.scaleFactor
    simp only [mul_pow,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3), sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  unfold coefficientAt FourAngles.coefficientAt
  rw [show (2 / 5 : ℝ) = (2 : ℕ) * (1 / 5 : ℝ) by norm_num,
    rpow_natCast_mul (factor_pos d).le, same, mul_rpow (by norm_num) (sq_nonneg _),
    rpow_natCast_mul (FourAngles.factor_pos d).le]
  ring

theorem factor_bounds :
    1.03456371594357 < (32 / 27 : ℝ) ^ (1 / 5 : ℝ) ∧
      (32 / 27 : ℝ) ^ (1 / 5 : ℝ) < 1.03456371594358 := by
  have eq : ((32 / 27 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = 32 / 27 := by
    rw [← rpow_mul_natCast (by norm_num), show (1 / 5 : ℝ) * (5 : ℕ) = 1 by norm_num, rpow_one]
  constructor
  · by_contra! bad
    have b := pow_le_pow_left₀ (by positivity) bad 5
    rw [eq] at b
    norm_num at b
  by_contra! bad
  have b := pow_le_pow_left₀ (by norm_num) bad 5
  rw [eq] at b
  norm_num at b

theorem half_coefficient :
    8.11152455857607 < coefficientAt (1 / 2) ∧ coefficientAt (1 / 2) < 8.11152455857608 := by
  have eq : coefficientAt (1 / 2) ^ 5 = (10 / 3 : ℝ) ^ 5 * (256 / 3) := by
    unfold coefficientAt scaleFactor
    rw [mul_pow, ← rpow_mul_natCast (by norm_num),
      show (2 / 5 : ℝ) * (5 : ℕ) = (2 : ℕ) by norm_num, rpow_natCast,
      mul_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    norm_num
  have p : 0 < coefficientAt (1 / 2) :=
    mul_pos (by norm_num) (rpow_pos_of_pos (factor_pos (by norm_num)) _)
  constructor
  · by_contra! bad
    have b := pow_le_pow_left₀ p.le bad 5
    rw [eq] at b
    norm_num at b
  by_contra! bad
  have b := pow_le_pow_left₀ (by norm_num) bad 5
  rw [eq] at b
  norm_num at b

end SquarePacking.WastedSpace.ThreeAngles

namespace SquarePacking.WastedSpace

/-- For fixed r the error is Oᵣ(L^(11 / 20)). The same upper bound holds
without a restriction on the orientations. -/
theorem three_orientation_profile_upper {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K,
      let L := (k : ℝ) + r
      minimumWaste L ≤ orientationWaste 3 L ∧
      orientationWaste 3 L ≤
        10 / 3 * (16 * Real.sqrt (4 / 3) * (1 - r)) ^ (2 / 5 : ℝ) * L ^ (3 / 5 : ℝ) +
        C * L ^ (11 / 20 : ℝ) := by
  obtain ⟨C,hC,K,h⟩ := ThreeAngles.uniform_upper (sub_pos.mpr hu)
  refine ⟨C,hC,K,?_⟩
  intro k hk L
  exact ⟨minimumWaste_le_orientationWaste 3 (by unfold L; positivity),
    h k hk r hr (by linarith)⟩

end SquarePacking.WastedSpace
