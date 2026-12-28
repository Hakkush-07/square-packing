module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sharp local secant coefficient

Keep the mean of the two angles in the leading term. A bound
using only their common cap would lose the desired factor.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Real

variable {x y b : ℝ}

theorem cos_difference (nx : 0 ≤ x) (ny : 0 ≤ y) :
    |cos x - cos y| ≤ (x + y) / 2 * |x - y| := by
  rw [cos_sub_cos,abs_mul,abs_mul,show |-(2 : ℝ)| = 2 by norm_num]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left abs_sin_le_abs (by norm_num : (0 : ℝ) ≤ 2))
    abs_sin_le_abs (abs_nonneg _) (by positivity)).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ (x + y) / 2),abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact le_of_eq (by ring)

theorem cos_product (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) (hb : b ≤ 1 / 2) :
    0 < cos x ∧ 0 < cos y ∧ 1 ≤ (1 + 2 * b^2) * (cos x * cos y) := by
  have n := hx.1.trans hx.2
  have small : b ^ 2 ≤ 1 / 4 := by nlinarith
  have low (z : ℝ) (h : z ∈ Icc 0 b) : 1 - b^2 / 2 ≤ cos z := by
    linarith [one_sub_sq_div_two_le_cos (x := z),pow_le_pow_left₀ h.1 h.2 2]
  have pos : 0 < 1 - b^2 / 2 := by linarith
  have cx := low x hx
  have cy := low y hy
  refine ⟨pos.trans_le cx,pos.trans_le cy,?_⟩
  have le : 1 - b^2 ≤ cos x * cos y := by
    apply le_trans _ (mul_le_mul cx cy pos.le (pos.trans_le cx).le)
    nlinarith [sq_nonneg (b^2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left le
    (show 0 ≤ 1 + 2 * b^2 by positivity))
  nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr small)]

def rise (x y : ℝ) := max ((cos y)⁻¹ - (cos x)⁻¹) 0

theorem rise_zero (nx : 0 ≤ y) (bx : x ≤ 1 / 2) (yx : y ≤ x) : rise x y = 0 := by
  have h := cos_le_cos_of_nonneg_of_le_pi nx (by linarith [two_le_pi] : x ≤ π) yx
  have pos := (cos_product ⟨nx.trans yx,bx⟩ ⟨nx,yx.trans bx⟩ le_rfl).1
  unfold rise
  rw [← one_div,← one_div]
  exact max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le pos h))

theorem sharp_secant (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) (hb : b ≤ 1 / 2) :
    rise x y ≤ ((x + y) / 2 + 2 * b^3) * |y - x| := by
  obtain ⟨cx,cy,div⟩ := cos_product hx hy hb
  have nx := hx.1
  have ny := hy.1
  have nb := nx.trans hx.2
  refine max_le ((le_abs_self _).trans ?_) (by positivity)
  rw [inv_sub_inv cy.ne' cx.ne',abs_div,abs_of_pos (mul_pos cy cx),
    mul_comm (cos y),div_le_iff₀ (mul_pos cx cy)]
  have k := cos_difference nx ny
  rw [abs_sub_comm y x]
  have gain := mul_le_mul_of_nonneg_left div (abs_nonneg (cos x - cos y))
  rw [mul_one,← mul_assoc] at gain
  apply gain.trans
  apply mul_le_mul_of_nonneg_right _ (mul_pos cx cy).le
  have u := mul_le_mul_of_nonneg_right k (show 0 ≤ 1 + 2 * b^2 by positivity)
  have e := mul_le_mul_of_nonneg_right (show (x + y) / 2 ≤ b by linarith [hx.2,hy.2])
    (by positivity : 0 ≤ 2 * b^2 * |x - y|)
  linarith only [e,u]

end SquarePacking.WastedSpace.SharpWaste.Spans
