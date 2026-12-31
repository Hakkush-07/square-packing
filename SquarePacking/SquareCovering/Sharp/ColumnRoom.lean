module

public import SquarePacking.SquareCovering.Sharp.Thresholds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict width and height budgets for the retained column -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {q s c u M T l w B f x X E L Δ A V : ℝ}

theorem column_width_room {a : ℝ} (h : Thresholds q s c u M T l w B f)
    (ox : 1 ≤ x) (sx : x ^ 36 ≤ X) (ce : E ≤ 20 * X) (side : L = X * x ^ 48)
    (gap : X = Δ * x ^ 72) (qa : q ≤ a) (ba : a ≤ 100)
    (narrow : gridWidthFactor * x ^ 23 ≤ q / 10000 * x ^ 48)
    (grid : straightFactor A V * 2 * M ^ 2 / (s * q) * x ^ 24 ≤ q / 10000 * x ^ 48) :
    let D := 1 / x ^ 48
    c * E / (M * D) + (s + s) * L + w * L + 0 + widthLoss x E +
      ((a - 3 * q / 4) * X / ((a - q / 2) * D) +
        straightFactor A V * X ^ 2 / excessTolerance (s * Δ) (q * D) (M * D)) < L := by
  intro D
  have hx : 0 < x := by linarith
  have px := (pow_pos hx 36).trans_le sx
  have pq := h.pos
  have pm : 0 < M := by linarith [h.cap]
  have ps := h.slack
  have pc := h.column
  have pl : 0 < L := side.symm ▸ mul_pos px (pow_pos hx 48)
  have pd : 0 < D := by unfold D; positivity
  have pa : 0 < a - q / 2 := by linarith
  have cost : c * E / (M * D) ≤ q / 10000 * L := by
    apply le_trans (b := c * (20 * X) / (M * D))
    · gcongr
    rw [show c * (20 * X) / (M * D) = c * 20 / M * L by rw [side]; unfold D; field_simp]
    exact mul_le_mul_of_nonneg_right h.width pl.le
  have width : widthLoss x E ≤ q / 10000 * L := by
    rw [side]
    exact (width_bound ox sx ce).trans ((le_of_eq (by ring :
      gridWidthFactor * X * x ^ 23 = gridWidthFactor * x ^ 23 * X)).trans
      ((mul_le_mul_of_nonneg_right narrow px.le).trans_eq (by ring)))
  have rate : (a - 3 * q / 4) * X / ((a - q / 2) * D) ≤ (1 - q / 400) * L := by
    rw [side, show (a - 3 * q / 4) * X / ((a - q / 2) * D) =
      ((a - 3 * q / 4) / (a - q / 2)) * (X * x ^ 48)
      by unfold D; field_simp]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ pa]
    nlinarith only [mul_le_mul_of_nonneg_right ba pq.le, sq_nonneg q]
  have rem : straightFactor A V * X ^ 2 / excessTolerance (s * Δ) (q * D) (M * D) ≤
      q / 10000 * L := by
    have g : Δ = X / x ^ 72 := (eq_div_iff (by positivity)).mpr gap.symm
    rw [g, side]
    apply le_trans (b := straightFactor A V * 2 * M ^ 2 / (s * q) * x ^ 24 * X)
    · exact le_of_eq (by unfold D excessTolerance; field_simp)
    exact (mul_le_mul_of_nonneg_right grid px.le).trans_eq (by ring)
  linarith only [cost, width, rate, rem, mul_le_mul_of_nonneg_right h.energy pl.le,
    mul_le_mul_of_nonneg_right h.fine pl.le, mul_pos pq pl]

theorem column_height (h : Thresholds q s c u M T l w B f)
    (ox : 1 ≤ x) (sx : x ^ 36 ≤ X) (ce : E ≤ 20 * X) (gap : X = Δ * x ^ 72)
    (small : rowHeightFactor M u * x ^ 23 ≤ s / (2 * M ^ 2) * x ^ 24) :
    let D := 1 / x ^ 48
    (M * D) ^ 2 * heightLoss (X * x ^ 23) (M * D) (u * D) (w * (X * x ^ 24) +
      launchLoss x (transportFactor * E) (widthLoss x E) (T * (1 / x ^ 24))) ≤ s * Δ := by
  intro D
  have hx : 0 < x := by linarith
  have px := (pow_pos hx 36).trans_le sx
  have pm : 0 < M := by linarith [h.cap]
  have fit : w + 60 * transportFactor / T ≤ s / (2 * M ^ 2) := by
    linarith only [h.rows, h.ratio, show s / (2 * M ^ 2) = 2 * (s / (4 * M ^ 2)) by ring]
  apply le_trans (b := (M * D) ^ 2 * (2 * (s / (2 * M ^ 2)) * (X * x ^ 24)))
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (row_bound ox sx ce h.tilt pm h.trim w).trans
    linarith only [mul_le_mul_of_nonneg_right small px.le,
      mul_le_mul_of_nonneg_right fit (show 0 ≤ X * x ^ 24 by positivity)]
  exact le_of_eq (by unfold D; rw [gap]; field_simp)

end SquarePacking.SquareCovering.Sharp
