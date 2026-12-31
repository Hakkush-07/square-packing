module

public import SquarePacking.SquareCovering.Sharp.ColumnRoom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All scale inequalities after fixing the geometric parameters -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {q s c u M T l w B f x X E L Δ A V : ℝ}

variable {δ G C R N : ℝ}

structure ComparisonScale (x q s u M T l w δ A V G C R N : ℝ) : Prop where
  big : 5 ≤ x
  tilt : 1 / x ^ 17 ≤ δ / 4
  ratio : 1 / x ^ 17 ≤ w
  move : G * (1 / x ^ 11) < δ
  col : M * (1 / x ^ 48) ≤ δ / 4
  trim : (M + u) * (1 / x ^ 48) ≤ δ / 2
  cut : M * (1 / x ^ 48) ≤ w * (1 / x ^ 24)
  cap : 2 * (T * (1 / x ^ 24)) ≤ w
  cube : (T * (1 / x ^ 24)) ^ 3 ≤ w * (1 / x ^ 24)
  step : 2 * x ^ 25 ≤ w * (l * x ^ 48)
  size : T * sizeFactor s u ≤ w * (l * x ^ 48)
  travel : 40 * transportFactor ≤ 1 / 4 * x ^ 23
  length : x ^ 48 ≤ 1 / 4 * x ^ 59
  rows : rowHeightFactor M u * x ^ 23 ≤ s / (2 * M ^ 2) * x ^ 24
  width : gridWidthFactor * x ^ 23 ≤ q / 10000 * x ^ 48
  grid : straightFactor A V * 2 * M ^ 2 / (s * q) * x ^ 24 ≤ q / 10000 * x ^ 48
  sectionFee : (gridWidthFactor + 2 * (3 + 2 * transportFactor * 20)) * 2 * T * x ^ 23 ≤ w * x ^ 24
  area : fieldFactor C R N T * x ^ 40 ≤ w * l * x ^ 48
  approx : 80 * A * (diskArea 200).toReal * x ^ 8 ≤ w * l * x ^ 48

theorem comparison_scale (h : Thresholds q s c u M T l w B f) (pd : 0 < δ) (A V G C R N : ℝ) :
    ∀ᶠ x : ℝ in atTop, ComparisonScale x q s u M T l w δ A V G C R N := by
  have pw := h.tol
  have pq := h.pos
  have ps := h.slack
  have pl := mul_pos pw h.step
  have pm : 0 < M := by linarith [h.cap]
  have pt := h.tilt
  have p : 0 < q / 10000 := by positivity
  have r : (0 : ℝ) < 1 / 4 := by norm_num
  filter_upwards [eventually_ge_atTop 5, small_power (show 0 < δ / 4 by positivity) 17 (by decide),
    small_power pw 17 (by decide), small_product pd G 11 (by decide),
    small_product (show 0 < δ / 4 by positivity) M 48 (by decide),
    small_product (show 0 < δ / 2 by positivity) (M + u) 48 (by decide),
    small_product pw M 24 (by decide), small_product pw (2 * T) 24 (by decide),
    small_product pw (T ^ 3) 48 (by decide), lower_power pl 2 (by decide : 25 < 48),
    lower_power pl (T * sizeFactor s u) (by decide : 0 < 48),
    lower_power r (40 * transportFactor) (by decide : 0 < 23),
    lower_power r 1 (by decide : 48 < 59),
    lower_power (show 0 < s / (2 * M ^ 2) by positivity) (rowHeightFactor M u)
      (by decide : 23 < 24),
    lower_power p gridWidthFactor (by decide : 23 < 48),
    lower_power p (straightFactor A V * 2 * M ^ 2 / (s * q)) (by decide : 24 < 48),
    lower_power pw ((gridWidthFactor + 2 * (3 + 2 * transportFactor * 20)) * 2 * T)
      (by decide : 23 < 24),
    lower_power pl (fieldFactor C R N T) (by decide : 40 < 48),
    lower_power pl (80 * A * (diskArea 200).toReal) (by decide : 8 < 48)]
    with x big tilt ratio move col trim cut cap cube step size
      travel len rows width grid fee area app
  have px : 0 < x := by linarith
  refine ⟨big, tilt.le, ratio.le, move, col.le, trim.le, ?_, by rw [← mul_assoc]; exact cap.le,
    ?_, by rwa [← mul_assoc w], ?_, ?_, ?_, rows, width, grid, fee, area, app⟩
  · exact le_trans (le_of_eq (by field_simp :
      M * (1 / x ^ 48) = M * (1 / x ^ 24) * (1 / x ^ 24)))
        (mul_le_mul_of_nonneg_right cut.le (by positivity))
  · exact le_trans (le_of_eq (by field_simp :
      (T * (1 / x ^ 24)) ^ 3 = T ^ 3 * (1 / x ^ 48) * (1 / x ^ 24)))
        (mul_le_mul_of_nonneg_right cube.le (by positivity))
  · simpa only [pow_zero, mul_one, mul_assoc] using size
  · simpa only [pow_zero, mul_one] using travel
  · simpa only [one_mul] using len

theorem ComparisonScale.room (d : ComparisonScale x q s u M T l w δ A V G C R N)
    (sl : l * 100 ≤ 1 / 4) (sx : x ^ 36 ≤ X) (ce : E ≤ 20 * X) :
    l * x ^ 48 + 2 * (transportFactor * E) < X * x ^ 23 := by
  have px : 0 < x := by linarith [d.big]
  have a : x ^ 48 ≤ 1 / 4 * (X * x ^ 23) := by
    apply d.length.trans
    rw [show x ^ 59 = x ^ 36 * x ^ 23 by ring]
    gcongr
  have b := mul_le_mul_of_nonneg_right d.travel ((pow_pos px 36).trans_le sx).le
  linarith only [a, b, mul_le_mul_of_nonneg_left ce transportFactor_pos.le,
    mul_le_mul_of_nonneg_right sl (pow_pos px 48).le, pow_pos px 48]

end SquarePacking.SquareCovering.Sharp
