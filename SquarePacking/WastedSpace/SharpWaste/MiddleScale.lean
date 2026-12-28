module

public import SquarePacking.WastedSpace.SharpWaste.StraightBoxes
public import SquarePacking.WastedSpace.SharpWaste.ColumnRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polynomial parameters for the middle scale

Take L = x³⁰, e = x⁻⁶ and d = e². The entering radius x¹⁵
allows for motion. A neighborhood charge x⁴ and a path threshold
x⁻⁷ give normalized error of order 1/x without logarithms.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem middle_room {x : ℝ} (hx : 202 ≤ x) :
    100 / (1 / x ^ 12) + x ^ 4 ≤ x ^ 15 / 2 := by
  have h : 1 ≤ x := by linarith
  have p := pow_le_pow_right₀ h (by decide : 4 ≤ 12)
  have b : 202 ≤ x ^ 3 := hx.trans (le_self_pow₀ h (by decide))
  rw [one_div, div_inv_eq_mul]
  linarith only [p, mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ x ^ 12)]

theorem middle_error {C x : ℝ} (hc : 0 < C) (hx : 1 ≤ x) :
    (1 / x ^ 12) ^ 2 * flatError C (100 / (1 / x ^ 12)) (1 / x ^ 7) (x ^ 4) ≤
      (800 + 40000 * (1 + 2 * Real.pi * (C + 400))) / x := by
  have xp : 0 < x := by linarith
  calc
    _ = (800 + 40000 * (1 / x ^ 6 + 2 * Real.pi * (C / x ^ 2 + 400 / x))) / x := by
      unfold flatError
      field_simp
      ring
    _ ≤ _ := by
      have a : 1 / x ^ 6 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hx)
      have b : C / x ^ 2 ≤ C := div_le_self hc.le (one_le_pow₀ hx)
      have c : 400 / x ≤ 400 := div_le_self (by norm_num) hx
      gcongr

theorem middle_width {A M C x E V : ℝ} (ha : 0 < A) (hm : 1 ≤ M)
    (hc : 0 < C) (hx : 1 ≤ x) (he : E ≤ M * x ^ 18) (hv : V ≤ C * x ^ 44) :
    A * E / (1 / x ^ 7) + 2 * x ^ 15 * (A * E) / x ^ 4 +
      V / (x ^ 15 / 4) + 2 * x ^ 15 ≤ (3 * A * M + 4 * C + 2) * x ^ 29 := by
  have hp : 0 < x := by linarith
  calc
    _ ≤ A * (M * x ^ 18) / (1 / x ^ 7) + 2 * x ^ 15 * (A * (M * x ^ 18)) / x ^ 4 +
        (C * x ^ 44) / (x ^ 15 / 4) + 2 * x ^ 15 := by gcongr
    _ = A * M * x ^ 25 + 2 * A * M * x ^ 29 + 4 * C * x ^ 29 + 2 * x ^ 15 := by
      field_simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 25 ≤ 29))
        (show 0 ≤ A * M from mul_nonneg ha.le (by linarith))
      linarith only [h, pow_le_pow_right₀ hx (by decide : 15 ≤ 29)]

end SquarePacking.WastedSpace.SharpWaste
