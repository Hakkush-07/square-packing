module

public import SquarePacking.WastedSpace.SharpWaste.SelectedSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Order of the errors for restarted pieces

Normalize before taking limits. At fixed N the term involving
the budget goes to zero when U grows and eU goes to zero. Only
the trace tolerance survives this first limit.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def slopeTolerance (C A N T α e U : ℝ) :=
  192 * (50 * (1 + 12 * Real.pi) * α +
    C * N * (3 / U + 10 * Real.pi * ((10 * (T + α) + A * N) * (e * U) + T * e)))

theorem slope_scale {C A N T α e U x y B q : ℝ}
    (pc : 0 < C) (pa : 0 < A) (pn : 0 < N) (nt : 0 ≤ T) (na : 0 ≤ α)
    (pe : 0 < e) (pu : 0 < U) (nx : 0 ≤ x) (ux : x ≤ 5 * U) (ly : U / 2 ≤ y)
    (nb : 0 ≤ B) (ub : B ≤ N * (e * U))
    (step : (y / 2) ^ 2 * |q| ≤
      12 * (2 * ((1 + 12 * Real.pi) * α * e * (5 * U) ^ 2) +
        C * B * (3 + 2 * Real.pi * x * (2 * (x * ((T + α) * e)) + A * B + T * e)))) :
    |q| / e ≤ slopeTolerance C A N T α e U := by
  have h : (U / 4) ^ 2 * |q| ≤
      12 * (2 * ((1 + 12 * Real.pi) * α * e * (5 * U) ^ 2) +
        C * (N * (e * U)) * (3 + 2 * Real.pi * (5 * U) *
          (2 * ((5 * U) * ((T + α) * e)) + A * (N * (e * U)) + T * e))) := by
    apply le_trans _ (step.trans ?_)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by linarith : U / 4 ≤ y / 2) 2) (abs_nonneg _)
    · gcongr
  rw [div_le_iff₀ pe]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (U / 4) ^ 2)
  apply h.trans_eq
  unfold slopeTolerance
  field_simp
  ring

theorem slope_limit {C A N T α : ℝ} {e U : ℕ → ℝ}
    (small : Filter.Tendsto e Filter.atTop (nhds 0))
    (long : Filter.Tendsto U Filter.atTop Filter.atTop)
    (thin : Filter.Tendsto (fun n => e n * U n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => slopeTolerance C A N T α (e n) (U n)) Filter.atTop
      (nhds (192 * (50 * (1 + 12 * Real.pi) * α))) := by
  have inv := tendsto_inv_atTop_zero.comp long
  have rate := (inv.const_mul 3).add (((thin.const_mul (10 * (T + α) + A * N)).add
    (small.const_mul T)).const_mul (10 * Real.pi))
  simpa only [slopeTolerance, div_eq_mul_inv, Function.comp_def, mul_zero, add_zero] using
    (((rate.const_mul (C * N)).const_add (50 * (1 + 12 * Real.pi) * α)).const_mul 192)

end SquarePacking.WastedSpace.SharpWaste
