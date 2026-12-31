module

public import SquarePacking.SquareCovering.Sharp.GridPrice
public import SquarePacking.SquareCovering.Sharp.SpanLaunch
public import SquarePacking.SquareCovering.Sharp.OneColumn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform estimates for the long grid and the discarded rows -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

theorem lower_power {w : ℝ} (pw : 0 < w) (c : ℝ) {i j : ℕ} (h : i < j) :
    ∀ᶠ x : ℝ in atTop, c * x ^ i ≤ w * x ^ j := by
  filter_upwards [small_product pw c (j - i) (by omega), eventually_gt_atTop 0] with x a px
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)] at a
  exact (mul_le_mul_of_nonneg_right a.le (pow_pos px i).le).trans_eq
    (by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h.le])

def gridWidthFactor :=
  2 * (8 * (transportFactor * 20) + 2 * (longWeight * 20) + 2 + 3 * transportFactor * 20)

variable {X E x T M u : ℝ}

theorem width_bound (ox : 1 ≤ x) (sx : x ^ 36 ≤ X) (ce : E ≤ 20 * X) :
    widthLoss x E ≤ gridWidthFactor * X * x ^ 23 := by
  have px : 0 < x := by linarith
  have px' := (pow_pos px 36).trans_le sx
  have ht := transportFactor_pos
  have := longWeight_pos
  have h : x ^ 26 ≤ X * x ^ 23 := ((power_mono ox (by decide : 26 ≤ 36)).trans sx).trans
    (le_mul_of_one_le_right px'.le (one_le_pow₀ ox))
  unfold widthLoss gridLoss longLoss
  rw [show 2 * x ^ 8 * (longWeight * E) / (1 / x ^ 11) = 2 * (longWeight * E) * x ^ 19
    by field_simp]
  apply le_trans (b := 2 * (8 * (transportFactor * (20 * X)) * x ^ 23 +
    2 * (longWeight * (20 * X)) * x ^ 23 + 2 * (X * x ^ 23) + 3 * transportFactor * (20 * X)))
  · gcongr
    decide
  unfold gridWidthFactor
  linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 23) ox)
    (show 0 ≤ transportFactor * X by positivity)]

def rowHeightFactor (M u : ℝ) :=
  8 * M / u + 3 * (2 * (9 * transportFactor * 20 + 2 * (1 + transportFactor * 20)) +
    gridWidthFactor + transportFactor * 20) + 6

theorem row_bound (ox : 1 ≤ x) (sx : x ^ 36 ≤ X) (ce : E ≤ 20 * X)
    (pt : 0 < T) (pm : 0 < M) (pu : 0 < u) (w : ℝ) :
    let D := 1 / x ^ 48
    heightLoss (X * x ^ 23) (M * D) (u * D)
      (w * (X * x ^ 24) + launchLoss x (transportFactor * E) (widthLoss x E) (T * (1 / x ^ 24))) ≤
      rowHeightFactor M u * X * x ^ 23 + (w + 60 * transportFactor / T) * (X * x ^ 24) := by
  intro D
  have px : 0 < x := by linarith
  have px' := (pow_pos px 36).trans_le sx
  have ht := transportFactor_pos
  have a := width_bound ox sx ce
  have b := mul_le_mul_of_nonneg_left ce ht.le
  have m := le_mul_of_one_le_right px'.le (one_le_pow₀ (n := 23) ox)
  have o := (one_le_pow₀ (n := 36) ox).trans sx
  have l := (power_mono ox (by decide : 26 ≤ 36)).trans sx
  have h := div_le_div_of_nonneg_right b (show 0 ≤ T * (1 / x ^ 24) by positivity)
  rw [show transportFactor * (20 * X) / (T * (1 / x ^ 24)) =
    (20 * transportFactor / T) * (X * x ^ 24)
    by field_simp] at h
  unfold rowHeightFactor heightLoss launchLoss rowLoss
  rw [show 8 * (X * x ^ 23) * (M * D) / (u * D) = 8 * M / u * X * x ^ 23 by unfold D; field_simp,
    show 60 * transportFactor / T = 3 * (20 * transportFactor / T) by ring]
  linarith only [a, b, h, l, m, o, mul_le_mul_of_nonneg_left m ht.le,
    mul_le_mul_of_nonneg_right b (pow_pos px 23).le]

theorem section_bound (ox : 1 ≤ x) (sx : x ^ 36 ≤ X) (ce : E ≤ 20 * X)
    (pt : 0 < T) {w : ℝ}
    (small : (gridWidthFactor + 2 * (3 + 2 * transportFactor * 20)) * 2 * T * x ^ 23 ≤ w * x ^ 24) :
    sectionCharge x E T ≤ w * X := by
  have px : 0 < x := by linarith
  have px' := (pow_pos px 36).trans_le sx
  have ht := transportFactor_pos
  have m := le_mul_of_one_le_right px'.le (one_le_pow₀ (n := 23) ox)
  have l := (power_mono ox (by decide : 8 ≤ 36)).trans sx
  have a := width_bound ox sx ce
  have b := mul_le_mul_of_nonneg_left (ce.trans (mul_le_mul_of_nonneg_left m
    (by norm_num : (0:ℝ) ≤ 20))) ht.le
  unfold sectionCharge
  field_simp
  linarith only [mul_le_mul_of_nonneg_right small px'.le,
    mul_le_mul_of_nonneg_left a pt.le, mul_le_mul_of_nonneg_left b pt.le,
    mul_le_mul_of_nonneg_left (l.trans m) pt.le]

end SquarePacking.SquareCovering.Sharp
