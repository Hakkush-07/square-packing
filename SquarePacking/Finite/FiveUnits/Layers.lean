module

public import SquarePacking.Finite.FiveUnits.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two uses of the same perimeter budget

For moderate offsets a split at height A + b suffices. Close to the
next grid we also retain the length of the superlevel set at that height.
The integral estimates on the layers are hypotheses in both arguments.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite.FiveUnits

variable {A b C : ℝ}

/-- Scalar tests for one row of the triangular estimate. -/
structure Valid (A b C : ℝ) : Prop where
  ha : 0 ≤ A
  hb : 0 ≤ b
  hle : b ≤ 0.095
  hc : 0 ≤ C
  small : C * ((A + b) / 2 + 0.8) ≤ 1
  large : C * (1.15 ^ 2 - 4 * (A + b) ^ 2 / 27) ≤ 0.8
  strict : 1 + C * (4 * (A + b) ^ 2 / 27) < A * (1 - (0.095 - b) / 2)

/-- Use the quadratic estimate only up to excess 0.8. Past that point
the total height bound alone pays for the contribution of the energy. -/
theorem triangular (v : Valid A b C) (t : LinearTest A b C 0.095)
    (total : t.energy ≤ 1.15 ^ 2)
    (split : t.energy ≤ 4 * (A + b) ^ 2 / 27 + (A + b) * t.excess / 2 + t.excess ^ 2) :
    False := by
  have h := v.strict.trans_le (linear_budget t v.ha v.hb v.hle (by norm_num) v.hc)
  rcases le_total t.excess 0.8 with le | le
  · have dn : 0 ≤ t.excess := intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      le_max_left ..
    linarith only [h, mul_le_mul_of_nonneg_left split v.hc,
      mul_le_mul_of_nonneg_right v.small dn,
      mul_le_mul_of_nonneg_left le (mul_nonneg v.hc dn)]
  · linarith only [h, le, v.large, mul_le_mul_of_nonneg_left total v.hc]

/-- The two bounds from slicing at level 1.751. Here z is the length of
that superlevel set and D is the area of the layers above the cut. -/
structure UpperLayers (D g : ℝ) : Prop where
  nonneg : 0 ≤ D
  small : D ≤ 0.32 → g ≤ 1.751 * (1 + D) / 4 + 0.55 * D ^ 2
  large : 0.32 ≤ D → ∃ z : ℝ, 0 ≤ z ∧ 1.751 * z ≤ 1 - D ∧
    g ≤ (1 - z) * ((1 - D) ^ 2 + D ^ 2 + 2 * 1.751 * D * z)

/-- For fixed z take the secant in D. Its slope decides which endpoint
to use. At the left endpoint, complete a square in z. -/
theorem upper_cost {D g : ℝ} (h : UpperLayers D g) :
    1 - D + 1.59 * g < 1.751 * (1 - 0.061 / 2) := by
  rcases le_total D 0.32 with hd | hd
  · linarith only [h.nonneg, hd, h.small hd, mul_nonneg h.nonneg (sub_nonneg.mpr hd)]
  obtain ⟨z, hz, cap, cost⟩ := h.large hd
  have hz1 : 0 ≤ 1 - z := by linarith
  have endpt : D ≤ 1 - 1.751 * z := by linarith
  have sec : g ≤ (1 - z) * (1 + 0.64 * (D + 1.751 * z - 1)) := by
    linarith only [cost, mul_nonneg hz1 (mul_nonneg (sub_nonneg.mpr hd)
      (sub_nonneg.mpr endpt))]
  rcases le_total (1.59 * 0.64 * (1 - z)) 1 with slope | slope
  · linarith only [sec, mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr hd),
      sq_nonneg (2 * 1.12064 * z - 0.55584)]
  · linarith only [sec, hd, cap, mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr endpt)]

/-- Exclude the triangular test with the smaller disk radius. -/
theorem upper (t : LinearTest 1.751 0 1.59 0.061) (h : UpperLayers t.excess t.energy) :
    False := by
  have bound := linear_budget t (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  linarith only [upper_cost h, bound]

end SquarePacking.Finite.FiveUnits
