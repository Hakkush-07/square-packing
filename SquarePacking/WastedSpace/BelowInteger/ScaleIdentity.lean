module

public import SquarePacking.WastedSpace.BelowInteger.AllSpans
public import SquarePacking.WastedSpace.Row.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Returning from the rescaled side to the original row
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open FourAngles

/-- The power 3/7 enters exactly at the condition on q x⁹.
The leading waste coefficient is unchanged by this normalization. -/
theorem scale_identities {L q r : ℝ} (pl : 0 < L) (pq : 0 < q) (e : q = 2 * (1 - r)) :
    let x := rootScale (L / q)
    q * x ^ 30 = L ∧ q * x ^ 9 = (q * L ^ (3 / 7 : ℝ)) ^ (7 / 10 : ℝ) ∧
      coefficientAt (1 / 2) * (q * x ^ 18) = coefficientAt r * L ^ (3 / 5 : ℝ) := by
  have pos := (div_pos pl pq).le
  intro x
  have pow (i : ℕ) : x ^ i = L ^ (1 / 30 * (i : ℝ)) / q ^ (1 / 30 * (i : ℝ)) := by
    unfold x rootScale
    rw [← Real.rpow_mul_natCast pos,Real.div_rpow pl.le pq.le]
  refine ⟨?_,?_,?_⟩
  · rw [pow]
    norm_num [mul_div_cancel₀ _ pq.ne']
  · rw [pow,Real.mul_rpow pq.le (by positivity),← Real.rpow_mul pl.le]
    norm_num
    rw [← mul_div_assoc,div_eq_iff (by positivity)]
    rw [mul_right_comm,← Real.rpow_add pq]
    norm_num [mul_comm]
  have hr : r ≤ 1 := by linarith
  have coef : coefficientAt r = coefficientAt (1 / 2) * q ^ (2 / 5 : ℝ) := by
    rw [Row.coefficient_eq hr,Row.coefficient_eq (by norm_num : (1 : ℝ) / 2 ≤ 1),
      mul_assoc _ _ (q ^ (2 / 5 : ℝ)),← Real.mul_rpow (by norm_num) pq.le,
      show (1 - 1 / 2) * q = 1 - r by linarith]
  rw [pow,coef]
  norm_num
  rw [← mul_div_assoc,← mul_div_assoc,div_eq_iff (by positivity)]
  rw [mul_right_comm _ (L ^ (3 / 5 : ℝ)),mul_assoc _ (q ^ (2 / 5 : ℝ)),← Real.rpow_add pq]
  norm_num [mul_assoc]

end SquarePacking.WastedSpace.BelowInteger
