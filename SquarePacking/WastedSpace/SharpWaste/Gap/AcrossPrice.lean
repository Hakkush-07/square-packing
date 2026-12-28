module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AcrossTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All costs of passing a reset back across the gap -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

variable {a b S x m w err M₀ : ℝ}

theorem across_price {N : ℕ} {G D : ℝ≥0∞}
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pb : 0 < b) (sb : b ≤ 1)
    (nm : 0 ≤ m) (nw : 0 ≤ w) (cost : err ∈ Icc 0 (b ^ 3))
    (margin : m ≤ M₀ * b * x ^ 12 / a) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (count : (N : ℝ) ≤ x ^ 12)
    (gain : G ≤ ENNReal.ofReal ((128 * S + 1) * b ^ 3 * x ^ 24))
    (drift : D ≤ ENNReal.ofReal (3 * b ^ 3 * x ^ 24)) :
    ENNReal.ofReal (b ^ 2) * (G +
      ENNReal.ofReal (5 * err * x ^ 24 + N * (8 * w + 4 * m))) +
      (ENNReal.ofReal (err * x ^ 24) + ENNReal.ofReal (2 * π) * D) ≤
    ENNReal.ofReal ((128 * S + 7 + (16 + 4 * M₀) / a + 6 * π) * b ^ 3 * x ^ 24) := by
  have ne := cost.1
  have edge : (N : ℝ) * (8 * w + 4 * m) ≤ (16 + 4 * M₀) / a * b * x ^ 24 := by
    apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 8 * w + 4 * m)).trans
    have h : 8 * w + 4 * m ≤ (16 + 4 * M₀) * b * x ^ 12 / a := by
      rw [le_div_iff₀ pa]
      linarith only [(le_div_iff₀ pa).mp margin,(le_div_iff₀ pa).mp window,
        mul_le_mul_of_nonneg_right (pow_le_of_le_one pb.le sb (by decide : 2 ≠ 0))
          (pow_nonneg px.le 12)]
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg px.le 12)).trans_eq
    ring
  have tiny : err ≤ b := cost.2.trans (pow_le_of_le_one pb.le sb (by decide))
  have small : b ^ 3 ≤ b := pow_le_of_le_one pb.le sb (by decide)
  have fees : (128 * S + 1) * b ^ 3 * x ^ 24 +
      (5 * err * x ^ 24 + N * (8 * w + 4 * m)) ≤
      (128 * S + 6 + (16 + 4 * M₀) / a) * b * x ^ 24 := by
    linarith only [edge,mul_le_mul_of_nonneg_right tiny (pow_nonneg px.le 24),
      mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ (128 * S + 1) * x ^ 24)]
  apply (add_le_add (mul_le_mul_right (add_le_add gain le_rfl) _)
    (add_le_add le_rfl (mul_le_mul_right drift _))).trans
  simp (disch := positivity) only [← ENNReal.ofReal_mul,← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left fees (sq_nonneg b),
    mul_le_mul_of_nonneg_right cost.2 (pow_nonneg px.le 24)]

end SquarePacking.WastedSpace.SharpWaste.Gap
