module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CoarseChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform cost of the ordinary and missing transitions -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

variable {a S b x w err η : ℝ}

/-- The two fixed-window ends at a transition and the two ends at
the high interval together cost at most 32 S b in units of x²⁴. -/
theorem coarse_width {n g d : ℕ} {X : Finset ℕ} (C : NodeChain (stepNodes n g X))
    (pa : 0 < a) (pb : 0 < b) (px : 0 < x) (pd : 0 < d)
    (len : b = g / (d : ℝ)) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (fine : (C.m : ℝ) ≤ 2 * a * S * d * x ^ 12) :
    4 * C.coarse.m * w ≤ 32 * S * b * x ^ 24 := by
  have count : (C.coarse.m : ℝ) * b ≤ 4 * a * S * x ^ 12 := by
    have sz : (C.coarse.m : ℝ) * g ≤ 2 * C.m := by exact_mod_cast C.coarse_size
    rw [len,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [sz,fine]
  apply (mul_le_mul_of_nonneg_left window (by positivity : 0 ≤ 4 * (C.coarse.m : ℝ))).trans
  rw [← mul_div_assoc,div_le_iff₀ pa]
  linarith only [mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ b * x ^ 12)]

/-- All terms except the initial phase on the returns. The additive
form allows the latter to be estimated later, with no finiteness premise. -/
theorem swept_price {N : ℕ} {R B G : ℝ≥0∞}
    (px : 0 < x) (ps : 0 < S) (pb : 0 < b) (sb : b ≤ 1)
    (na : 0 ≤ η) (narrow : η ≤ b) (ne : 0 ≤ err) (tiny : err ≤ b ^ 3)
    (size : 4 * N * w ≤ 32 * S * b * x ^ 24)
    (ordinary : B ≤ ENNReal.ofReal ((2 + 180 * S) * b ^ 3 * x ^ 24))
    (gaps : G ≤ ENNReal.ofReal (3 * b ^ 3 * x ^ 24)) :
    ENNReal.ofReal (b ^ 2) * ENNReal.ofReal (η * x ^ 24) +
      (ENNReal.ofReal (b ^ 2) * ENNReal.ofReal (9 * err * x ^ 24 + 4 * N * w) + R) +
      (ENNReal.ofReal (err * x ^ 24) + ENNReal.ofReal (2 * π) * (B + G)) ≤
      R + ENNReal.ofReal ((11 + 32 * S + 2 * π * (5 + 180 * S)) * b ^ 3 * x ^ 24) := by
  have edge : 9 * err * x ^ 24 + 4 * N * w ≤ (9 + 32 * S) * b * x ^ 24 := by
    have le : err ≤ b := tiny.trans (pow_le_of_le_one pb.le sb (by decide))
    linarith only [size,mul_le_mul_of_nonneg_right le (pow_nonneg px.le 24)]
  have price := ENNReal.ofReal_le_ofReal edge
  apply (add_le_add (add_le_add le_rfl (add_le_add (mul_le_mul_right price _) le_rfl))
    (add_le_add le_rfl (mul_le_mul_right (add_le_add ordinary gaps) _))).trans
  rw [add_comm _ R,add_left_comm _ R,add_assoc R]
  apply add_le_add le_rfl
  simp (disch := positivity) only [← ENNReal.ofReal_mul,← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right narrow (by positivity : 0 ≤ b ^ 2 * x ^ 24),
    mul_le_mul_of_nonneg_right tiny (pow_nonneg px.le 24)]

end SquarePacking.WastedSpace.SharpWaste.Gap
