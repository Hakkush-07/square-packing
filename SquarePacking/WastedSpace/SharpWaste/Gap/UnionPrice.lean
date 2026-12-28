module

public import SquarePacking.WastedSpace.SharpWaste.Gap.UnionHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The cost of a running history has a fourth power of block size -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

variable {x a p b S err : ℝ} {g d : ℕ}

/-- Upper bound on the high clock speed, uniform in the grid. -/
theorem high_rate (px : 0 < x) (pa : 0 < a) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) : 1 - cos p ≤ 4 * a / x ^ 12 := by
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ p * x ^ 6) tilt 2,
    sq_sqrt (by positivity : 0 ≤ 2 * a),
    mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x := p)) (pow_nonneg px.le 12)]

theorem block_duration (px : 0 < x) (pa : 0 < a) (pd : 0 < d) (wide : 2 * (d * a) ≤ x) :
    2 * (x ^ 12 / (d * a) + 2 * x ^ 11) * g ≤ 4 * (g / (d : ℝ)) * x ^ 12 / a := by
  have h : 2 * x ^ 11 ≤ x ^ 12 / (d * a) := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [mul_le_mul_of_nonneg_right wide (pow_nonneg px.le 11)])
  apply (mul_le_mul_of_nonneg_right (by linarith only [h] :
    2 * (x ^ 12 / (d * a) + 2 * x ^ 11) ≤ 4 * (x ^ 12 / (d * a))) (Nat.cast_nonneg g)).trans_eq
  field_simp

def unionPrice (a S b err : ℝ) := (8 * a + 1) * err + 32 * b ^ 4 * S

theorem union_price (px : 0 < x) (pa : 0 < a) (ns : 0 ≤ S) (ne : 0 ≤ err)
    (pb : 0 < b) (sb : b ≤ 1) {P Z D V B : ℝ≥0∞}
    (rate : P ≤ ENNReal.ofReal (4 * a / x ^ 12))
    (dur : D * g ≤ ENNReal.ofReal (4 * b * x ^ 12 / a))
    (cost : Z ≤ ENNReal.ofReal (8 * b ^ 3 * (a / x ^ 12 * (S * x ^ 24))))
    (flux : 24 * g * V ≤ ENNReal.ofReal (err * x ^ 24))
    (base : B ≤ ENNReal.ofReal (2 * err * x ^ 36)) :
    P * B + D * (g * (Z + P * (g * V))) ≤ ENNReal.ofReal (unionPrice a S b err * x ^ 24) := by
  have low : D * g * P ≤ 24 := by
    apply (mul_le_mul' dur rate).trans
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    rw [show 4 * b * x ^ 12 / a * (4 * a / x ^ 12) = 16 * b by field_simp; ring]
    linarith
  rw [← mul_assoc D,mul_add,← mul_assoc (D * _),← add_assoc]
  apply (add_le_add (add_le_add (mul_le_mul' rate base) (mul_le_mul' dur cost))
    ((mul_le_mul_left low _).trans ((mul_assoc _ _ _).symm.trans_le flux))).trans
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold unionPrice
  field_simp
  exact le_of_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste.Gap
