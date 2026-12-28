module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GapPrice
public import SquarePacking.WastedSpace.SharpWaste.Gap.StripSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of growth withdrawals and margins at exceptional starts -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real Spans

variable {x a S b p w m M : ℝ}

/-- On growth blocks the loss of high width is already small before
multiplication by the clipping height. -/
theorem withdrawal_scale {G Q : ℝ≥0∞} (pa : 0 < a) (px : 0 < x) (ps : 0 < S)
    (pb : 0 < b) (pp : 0 < p) (small : p ≤ π) (tilt : √(2 * a) / 2 ≤ p * x ^ 6)
    (mass : ENNReal.ofReal (1 - cos p) * G ≤
      ENNReal.ofReal (8 * b ^ 3 * (a / x ^ 12 * (S * x ^ 24))) +
      ENNReal.ofReal (1 - cos p) * Q)
    (flow : Q ≤ ENNReal.ofReal (b ^ 3 * x ^ 24)) :
    G ≤ ENNReal.ofReal ((128 * S + 1) * b ^ 3 * x ^ 24) := by
  have raw : a ≤ 16 * (1 - cos p) * x ^ 12 := by
    linarith only [pow_le_pow_left₀ (by positivity) tilt 2,
      sq_sqrt (by positivity : 0 ≤ 2 * a),
      mul_le_mul_of_nonneg_right (turn_lower pp small) (pow_nonneg px.le 12)]
  have pk : 0 < 1 - cos p := by nlinarith [turn_lower pp small]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pk).ne' ENNReal.ofReal_ne_top).mp
  apply (mass.trans (add_le_add le_rfl (mul_le_mul_right flow _))).trans
  rw [← ENNReal.ofReal_mul pk.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul pk.le]
  apply ENNReal.ofReal_le_ofReal
  rw [show a / x ^ 12 * (S * x ^ 24) = a * S * x ^ 12 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right raw (by positivity : 0 ≤ b ^ 3 * S * x ^ 12)]

theorem Thin.count {ι : Type} {I : Finset ι} {l u : ι → ℝ} {H θ : ℝ}
    (thin : Thin I l u x H θ) (px : 0 < x) (nh : 0 ≤ H) (st : θ ∈ Ioc 0 1) :
    (I.card : ℝ) ≤ x ^ 12 := by
  have pt := st.1
  have cost : I.card * ENNReal.ofReal (2 * (H + 20) * x ^ 12) ≤
      ENNReal.ofReal (θ / 2 * x ^ 24) := le_add_self.trans thin
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at cost
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 40 * x ^ 12)
  linarith only [cost, mul_nonneg (Nat.cast_nonneg I.card : (0 : ℝ) ≤ _)
    (mul_nonneg nh (pow_nonneg px.le 12)),
    mul_le_mul_of_nonneg_right st.2 (pow_nonneg px.le 24),pow_nonneg px.le 24]

/-- At ordinary growth starts only a window-width is lost per end.
At resets and gaps we can afford an additional margin on the block scale. -/
theorem core_price {G : ℝ≥0∞} {J K N : ℕ}
    (pa : 0 < a) (px : 0 < x) (ps : 0 < S) (pb : 0 < b) (sb : b ≤ 1)
    (nm : 0 ≤ m) (nM : 0 ≤ M) (pad : m ≤ M * b * x ^ 12 / a)
    (nw : 0 ≤ w) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (withdraw : G ≤ ENNReal.ofReal ((128 * S + 1) * b ^ 3 * x ^ 24))
    (starts : (J : ℝ) * b ≤ 2 * a * S * x ^ 12)
    (resets : (K : ℝ) ≤ 10 * (a / x ^ 12 * (S * x ^ 24))) (gaps : (N : ℝ) ≤ x ^ 12) :
    ENNReal.ofReal (b ^ 2) * (G + J * ENNReal.ofReal (2 * w) +
      ((K : ℝ≥0∞) + N) * ENNReal.ofReal (2 * (w + 2 * m))) ≤
      ENNReal.ofReal ((136 * S + 1 + (10 * S + 1 / a) * (4 + 4 * M)) * b ^ 3 * x ^ 24) := by
  have first : (J : ℝ) * (2 * w) ≤ 8 * S * b * x ^ 24 := by
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_left window (by positivity : 0 ≤ (J : ℝ) * 2)).trans
    rw [← mul_div_assoc,div_le_iff₀ pa]
    linarith only [mul_le_mul_of_nonneg_right starts (by positivity : 0 ≤ b * x ^ 12)]
  have count : (K : ℝ) + N ≤ (10 * a * S + 1) * x ^ 12 := by
    rw [show a / x ^ 12 * (S * x ^ 24) = a * S * x ^ 12 by field_simp] at resets
    linarith
  have width : 2 * (w + 2 * m) ≤ (4 + 4 * M) * b * x ^ 12 / a := by
    rw [le_div_iff₀ pa]
    linarith only [(le_div_iff₀ pa).mp window,(le_div_iff₀ pa).mp pad,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pb.le sb) (pow_nonneg px.le 12)]
  have ends : ((K : ℝ) + N) * (2 * (w + 2 * m)) ≤
      (10 * S + 1 / a) * (4 + 4 * M) * b * x ^ 24 := by
    apply (mul_le_mul count width (by positivity) (by positivity)).trans_eq
    field_simp
  have cube : b ^ 3 ≤ b := pow_le_of_le_one pb.le sb (by decide : 3 ≠ 0)
  apply (mul_le_mul_right (add_le_add (add_le_add withdraw le_rfl) le_rfl) _).trans
  simp (disch := positivity) only [← ENNReal.ofReal_natCast,← ENNReal.ofReal_add,
    ← ENNReal.ofReal_mul]
  apply ENNReal.ofReal_le_ofReal
  have small := mul_le_mul_of_nonneg_right cube (by positivity : 0 ≤ (128 * S + 1) * x ^ 24)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add small first) ends)
    (sq_nonneg b)]

end SquarePacking.WastedSpace.SharpWaste.Gap
