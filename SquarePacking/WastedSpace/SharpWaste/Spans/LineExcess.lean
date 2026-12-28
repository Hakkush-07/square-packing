module

public import SquarePacking.WastedSpace.SharpWaste.Spans.SelectLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for the upper angle cut

The excess at the smaller cutoff bounds the energy above the larger
one. Choosing the excess tolerance after the variation bound makes
this cost as small as the discarded low moment.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

def excessTolerance (σ ε T : ℝ) := σ * ε / (2 * T ^ 2)

variable {f g w : ℝ → ℝ} {L x a b T η ε σ : ℝ}

def upperLoss (g : ℝ → ℝ) (L x b T ε : ℝ) (t : ℝ) :=
  ENNReal.ofReal (2 * T ^ 2 / (ε * x ^ 12)) *
    (Icc (-2) (L + 2)).indicator (fun t =>
      ENNReal.ofReal (g t - (b / 2 + ε / 2) / x ^ 12)) t

theorem upperLoss_measurable (c : Continuous g) :
    Measurable (upperLoss g L x b T ε) :=
  measurable_const.mul ((c.measurable.sub_const _).ennreal_ofReal.indicator measurableSet_Icc)

theorem LineData.upper_cost (r : LineData f g w x a b T η ε σ (excessTolerance σ ε T) L)
    (px : 0 < x) (pt : 0 < T) (pe : 0 < ε) :
    (∫⁻ t, upperLoss g L x b T ε t) ≤ ENNReal.ofReal σ := by
  unfold upperLoss
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator measurableSet_Icc]
  apply (mul_le_mul_right r.high _).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by unfold excessTolerance; field_simp; exact le_rfl)

theorem LineData.upper_point (r : LineData f g w x a b T η ε σ (excessTolerance σ ε T) L)
    (px : 0 < x) (pe : 0 < ε) {t : ℝ} (ht : t ∈ Icc (-2) (L + 2))
    (large : (b / 2 + ε) / x ^ 12 ≤ g t) :
    ENNReal.ofReal (f t ^ 2) ≤ upperLoss g L x b T ε t := by
  rw [upperLoss,indicator_of_mem ht,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (r.rate.max_bound t) 2).trans
  have eq : ε / (2 * x ^ 12) = (b / 2 + ε) / x ^ 12 - (b / 2 + ε / 2) / x ^ 12 := by
    field_simp
    ring
  rw [show (T / x ^ 12) ^ 2 = 2 * T ^ 2 / (ε * x ^ 12) * (ε / (2 * x ^ 12)) by
    field_simp,eq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub large le_rfl) (by positivity)

end SquarePacking.WastedSpace.SharpWaste.Spans
