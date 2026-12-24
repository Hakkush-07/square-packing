module

public import SquarePacking.Deficiency.Coefficients.Charging
public import SquarePacking.Deficiency.Coefficients.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The doubled middle cost and the coefficient

Only H is fixed before optimizing the scale. The two other budgets
may depend on the scale and on the finite strip selection.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Coefficients.Middle

/-- Geometric input after sampling under the smaller cap. -/
def JointWalls (H Y c : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u ^ 3 * (c * H) ≤ 256 / 5 →
    ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧ L + 2 * B + H ≤ 4 ∧
      5 / 6 * Y * u ^ 2 * (32 / 5 - u ^ 3 * (c * H) / 8) ^ 2 ≤ L * B

theorem product {L B H : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B) (sum : L + 2 * B + H ≤ 4) :
    L * B ≤ (4 - H) ^ 2 / 8 := by
  nlinarith only [sq_nonneg (L - 2 * B),
    pow_le_pow_left₀ (by positivity) (show L + 2 * B ≤ 4 - H by linarith) 2]

/-- The same pair of relaxed budgets works for every u once Y is doubled. -/
theorem relax {H Y c : ℝ} (wall : JointWalls H Y c) :
    Walls ((4 - H) / 2) ((4 - H) / 2) H (2 * Y) c := by
  intro u hu limit
  obtain ⟨L, B, hl, hb, total, le⟩ := wall u hu limit
  linarith only [le.trans (product hl hb total)]

/-- The eighth power increases by a factor of eight. The packing-to-wall
argument, including the geometric incidence hypotheses, is a paper input. -/
theorem improved {H Y C c : ℝ} (hh : 0 ≤ H) (h4 : H ≤ 4)
    (hy : 0 < Y) (scale : Y ^ 3 * C ^ 8 = 1) (hc : 0 < c) (wall : JointWalls H Y c) :
    8 * ((128 / 15 : ℝ) ^ 3 * (64 / (5 * c)) ^ 2) ≤ C ^ 8 := by
  let t : ℝ := (8 : ℝ) ^ (((8 : ℕ) : ℝ)⁻¹)
  have ht : t ^ 8 = 8 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have h : (2 * Y) ^ 3 * (C / t) ^ 8 = 1 := by
    rw [div_pow, ht]
    linarith only [scale]
  have pos : 0 ≤ (4 - H) / 2 := by linarith
  have le := coefficient pos pos hh (by linarith) (by positivity) h hc (relax wall)
  rw [div_pow C t, ht] at le
  linarith only [le]

/-- Optimized path price with the two-trace improvement of Appendix P.
The hypothesis c² = c₀²/8 records both factors in the price. -/
theorem numerical {H Y C c : ℝ} (hh : 0 ≤ H) (h4 : H ≤ 4)
    (hy : 0 < Y) (scale : Y ^ 3 * C ^ 8 = 1) (hc : 0 < c)
    (price : c ^ 2 = (19794 / 100000 : ℝ) ^ 2 / 8) (wall : JointWalls H Y c) :
    (439804651110400000 : ℝ) / 2644666443 ≤ C ^ 8 := by
  have le := improved hh h4 hy scale hc wall
  rw [div_pow (64 : ℝ), mul_pow (5 : ℝ), price] at le
  norm_num at le ⊢
  exact le

end SquarePacking.Deficiency.Coefficients.Middle
