module

public import SquarePacking.SquareCovering.Sharp.PriceMinimum
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Balancing horizontal and return costs on the selected column -/

@[expose] public section
noncomputable section

open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

theorem peak_price {a p e : ℝ} (pa : 0 < a) (ba : a ≤ 100) (pe : 0 < e) :
    (p * e ^ 2 * a) / (peakScale a * e) = p * e * (peakScale a / 8) := by
  rw [← (peakScale_spec pa ba).2.2]
  have := (peakScale_spec pa ba).1
  field_simp

theorem moment_price {a p e X Y R U w H h : ℝ} {I J : ℝ≥0∞}
    (px : 0 < X) (pe : 0 < e) (pp : 0 < p) (pa : 0 < a) (ba : a ≤ 100)
    (ny : 0 ≤ Y) (nr : 0 ≤ R) (nu : 0 ≤ U) (pw : 0 < w) (sh : H ≤ w)
    (high : h ≤ Y / 2 + w * X) (err : J ≤ ENNReal.ofReal (U * (p * e * X)))
    (pay : 2 * (ENNReal.ofReal p * I) ≤ 2 * J +
      ENNReal.ofReal (p * e ^ 2 * a / (peakScale a * e)) *
        (ENNReal.ofReal (1 + H) * ENNReal.ofReal h) +
      ENNReal.ofReal (peakScale a * e / 8 + w * e / 2) * (ENNReal.ofReal (1 + 4 * H) *
        (ENNReal.ofReal p * ENNReal.ofReal R) / 2)) :
    2 * (ENNReal.ofReal p * I) ≤ ENNReal.ofReal (p * e * (2 * U * X +
      (peakScale a / 16 + w / 4) * (1 + 4 * w) * (Y + R + 2 * w * X))) := by
  have pd := (peakScale_spec pa ba).1
  rw [peak_price pa ba pe] at pay
  apply pay.trans
  apply le_trans (b := 2 * ENNReal.ofReal (U * (p * e * X)) +
    ENNReal.ofReal (p * e * (peakScale a / 8 + w / 2)) *
      (ENNReal.ofReal (1 + 4 * w) * ENNReal.ofReal (Y / 2 + w * X)) +
    ENNReal.ofReal (peakScale a * e / 8 + w * e / 2) * (ENNReal.ofReal (1 + 4 * w) *
      (ENNReal.ofReal p * ENNReal.ofReal R) / 2))
  · have : H ≤ 4 * w := by linarith
    gcongr; linarith
  simp (disch := positivity) only [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add, ← ENNReal.ofReal_div_of_pos]
  exact le_of_eq (congrArg _ (by ring))

theorem clear_moment {a p e X D Δ s U : ℝ} {I : ℝ≥0∞}
    (pe : 0 < e) (pp : 0 < p) (pa : 0 < a) (pd : 0 < D)
    (gap : Δ = D * e * X) (nu : 0 ≤ U)
    (low : ENNReal.ofReal (2 * Δ - 4 * (s * Δ)) ≤ ENNReal.ofReal (a * D) * I)
    (high : 2 * (ENNReal.ofReal p * I) ≤ ENNReal.ofReal (p * e * U)) :
    (4 - 8 * s) * X ≤ a * U := by
  have bound : 2 * (ENNReal.ofReal p * ENNReal.ofReal (2 * Δ - 4 * (s * Δ))) ≤
      ENNReal.ofReal (a * D) * ENNReal.ofReal (p * e * U) := by
    apply (mul_le_mul_right (mul_le_mul_right low _) _).trans
    rw [show 2 * (ENNReal.ofReal p * (ENNReal.ofReal (a * D) * I)) =
      ENNReal.ofReal (a * D) * (2 * (ENNReal.ofReal p * I)) by ac_rfl]
    exact mul_le_mul_right high _
  rw [← ENNReal.ofReal_mul pp.le, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), gap] at bound
  apply le_of_mul_le_mul_left _ (show 0 < p * D * e by positivity)
  linarith only [bound]

end SquarePacking.SquareCovering.Sharp
