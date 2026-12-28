module

public import SquarePacking.WastedSpace.SharpWaste.Spans.TestSpan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rescaling the two span inequalities
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

/-- Factoring out the shortfall from the path inequality leaves the
same balance between peak and return costs. -/
theorem path_budget_mul {q : ℝ} (pq : 0 < q) (x p c d t B ζ η σ ξ w V : ℝ)
    (peak jump : ℝ≥0∞) :
    pathBudget x p c d t B ζ η (σ * q) ξ (q * w) V
      (ENNReal.ofReal q * peak) (ENNReal.ofReal q * jump) =
    ENNReal.ofReal q * pathBudget x p c d t B ζ η σ ξ w V peak jump := by
  unfold pathBudget separateBudget
  dsimp only
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal pq.le,
    show 4 * (σ * q) / η ^ 2 * x ^ 24 = q * (4 * σ / η ^ 2 * x ^ 24) by ring,
    show q * peak.toReal / 2 + 2 * ξ * ((diskArea 200).toReal * (q * w)) =
      q * (peak.toReal / 2 + 2 * ξ * ((diskArea 200).toReal * w)) by ring,
    show 18 * lineFactor * p * (q * w) = q * (18 * lineFactor * p * w) by ring,
    show ζ * (q * w) / (1 / x ^ 6) ^ 2 = q * (ζ * w / (1 / x ^ 6) ^ 2) by ring,
    show (2 * x ^ 2 + 2) * V * ((diskArea 200).toReal * (q * w)) =
      q * ((2 * x ^ 2 + 2) * V * ((diskArea 200).toReal * w)) by ring]
  simp only [ENNReal.ofReal_mul pq.le,energyBill]
  ring

/-- The two edge strips each have fixed width 3x². The extra 6 in the
exceptional-width coefficient absorbs them once q x⁹ ≥ 1. -/
theorem jump_budget_mul {q x k : ℝ} (pq : 0 < q) (hx : 1 ≤ x) (room : 1 ≤ q * x ^ 9)
    (nk : 0 ≤ k) (p B T η σ Z δ C U t w : ℝ) (mass : ℝ≥0∞) :
    jumpBudget x p B T η (σ * q) (Z * q) k δ C (U * q) t (q * w) (ENNReal.ofReal q * mass) ≤
      ENNReal.ofReal q * jumpBudget x p B T η σ (Z + 6) k δ C U t w mass := by
  have px := zero_lt_one.trans_le hx
  have large : 1 ≤ q * x ^ 21 := room.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 9 ≤ 21)) pq.le)
  have pad : (Z * q * x ^ 23 + 2 * (3 * x ^ 2)) * (2 * k * (1 / x ^ 6)) ≤
      q * (((Z + 6) * x ^ 23 + 2 * (3 * x ^ 2)) * (2 * k * (1 / x ^ 6))) := by
    rw [← mul_assoc q]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right large (sq_nonneg x),
      mul_nonneg pq.le (sq_nonneg x)]
  unfold jumpBudget
  dsimp only
  unfold densityPrice ratePrice endpointPrice highPrice
  apply le_trans (add_le_add (mul_le_mul_right (add_le_add (mul_le_mul_right
    (add_le_add le_rfl (mul_le_mul_right (add_le_add (add_le_add
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal pad) _) le_rfl) le_rfl) _)) _) le_rfl) _) le_rfl)
  rw [show 4 * (σ * q) / η ^ 2 * x ^ 24 = q * (4 * σ / η ^ 2 * x ^ 24) by ring,
    show 18 * lineFactor * p * (q * w) = q * (18 * lineFactor * p * w) by ring,
    show fluxFactor * (q * w) = q * (fluxFactor * w) by ring,
    show lineFactor * (q * w) = q * (lineFactor * w) by ring,
    show (6 * x ^ 2 + 3) * C * ((diskArea 200).toReal * (q * w)) =
      q * ((6 * x ^ 2 + 3) * C * ((diskArea 200).toReal * w)) by ring,
    show U * q * x ^ 34 = q * (U * x ^ 34) by ring]
  simp only [ENNReal.ofReal_mul pq.le]
  exact le_of_eq (by ring)

end SquarePacking.WastedSpace.BelowInteger
