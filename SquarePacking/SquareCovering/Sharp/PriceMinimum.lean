module

public import SquarePacking.SquareCovering.Sharp.Minimum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering the sharp minimum from the cheaper comparison -/

@[expose] public section
noncomputable section

namespace SquarePacking.SquareCovering.Sharp

open Real

theorem coefficient_le : coefficient ≤ 20 := by
  unfold coefficient
  exact div_le_self (by norm_num) (one_le_rpow (by norm_num) (by norm_num))

def peakScale (a : ℝ) := 2 * √2 * √a

theorem peakScale_spec {a : ℝ} (pa : 0 < a) (ba : a ≤ 100) :
    0 < peakScale a ∧ peakScale a ≤ 32 ∧ a / peakScale a = peakScale a / 8 := by
  have pd : 0 < peakScale a := by unfold peakScale; positivity
  have sq : peakScale a ^ 2 = 8 * a := by
    unfold peakScale
    rw [mul_pow, mul_pow, sq_sqrt pa.le, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  exact ⟨pd, by nlinarith, (div_eq_iff pd.ne').mpr (by linarith)⟩

/-- The two omitted costs pay the same price after choosing the peak threshold. -/
theorem price_minimum {X E q a Y : ℝ} (px : 0 < X) (pq : 0 < q) (sq : q ≤ 1)
    (ce : E ≤ 20 * X) (pa : 0 < a)
    (cheap : 2 * (a - q) * X + Y ≤ (1 + 2 * q) * E)
    (paid : (4 - 4 * q) * X ≤ a * (peakScale a / 16) * Y) :
    (coefficient - 62 * q) * X ≤ E := by
  have pd : 0 < peakScale a := by unfold peakScale; positivity
  have eq : (16*√2 / (√a) ^ 3) * (a * (peakScale a / 16)) = 4 := by
    unfold peakScale
    field_simp
    nlinarith [sq_sqrt pa.le, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have price : (1 - q) * X * (16*√2 / (√a) ^ 3) ≤ Y := by
    have aux := mul_le_mul_of_nonneg_left paid (show 0 ≤ 16*√2 / (√a) ^ 3 by positivity)
    rw [← mul_assoc _ _ Y, eq] at aux
    linarith only [aux]
  have low := mul_le_mul_of_nonneg_left (minimum pa).1
    (mul_nonneg (sub_nonneg.mpr sq) px.le)
  unfold cost at low
  linarith only [price, low, cheap, mul_le_mul_of_nonneg_left ce pq.le,
    mul_le_mul_of_nonneg_right coefficient_le (mul_pos pq px).le,
    show 0 < q * a * X by positivity]

/-- Work with absolute errors against the profile. This also handles a
vanishing normalized low variation without dividing by its limit. -/
theorem priced_bound {X E q s w a Y U : ℝ} (px : 0 < X) (pq : 0 < q) (sq : q ≤ 1)
    (ce : E ≤ 20 * X) (qa : q ≤ a) (ny : 0 ≤ Y)
    (cheap : 2 * (a - q) * X + Y ≤ (1 + 2 * q) * E)
    (ss : s ≤ q / 8) (pw : 0 < w) (sw : w ≤ q / 10000000) (su : U ≤ q / 100)
    (paid : (4 - 8 * s) * X ≤ a * (2 * U * X +
      (peakScale a / 16 + w / 4) * (1 + 4 * w) * (Y + 2 * w * X))) :
    (coefficient - 62 * q) * X ≤ E := by
  have pa := pq.trans_le qa
  have budget : 2 * (a - q) * X + Y ≤ 60 * X := cheap.trans
    ((mul_le_mul_of_nonneg_left ce (by positivity)).trans (by nlinarith))
  have ba : a ≤ 100 := le_of_mul_le_mul_right (by nlinarith) px
  have by' : Y ≤ 60 * X := by nlinarith
  obtain ⟨pd, bd, _⟩ := peakScale_spec pa ba
  have ow : w ≤ 1 := by linarith
  have e₁ : (peakScale a / 16 + w / 4) * (1 + 4 * w) ≤ peakScale a / 16 + 10 * w := by
    nlinarith [mul_le_mul_of_nonneg_right bd pw.le]
  have e₂ : (peakScale a / 16 + w / 4) * (1 + 4 * w) * (Y + 2 * w * X) ≤
      peakScale a / 16 * Y + 624 * w * X := by
    apply (mul_le_mul_of_nonneg_right e₁ (by positivity : 0 ≤ Y + 2 * w * X)).trans
    linarith only [mul_le_mul_of_nonneg_left by' pw.le,
      mul_le_mul_of_nonneg_right (show peakScale a / 16 + 10 * w ≤ 12 by linarith)
        (show 0 ≤ w * X by positivity)]
  apply price_minimum px pq sq ce pa cheap
  have e₃ : 2 * U * X + (peakScale a / 16 + w / 4) * (1 + 4 * w) * (Y + 2 * w * X) ≤
      peakScale a / 16 * Y + 3 * q / 100 * X := by
    linarith only [e₂, mul_le_mul_of_nonneg_right sw px.le, mul_le_mul_of_nonneg_right su px.le,
      mul_pos pq px]
  linarith only [paid, mul_le_mul_of_nonneg_left e₃ pa.le, mul_le_mul_of_nonneg_right ss px.le,
    mul_le_mul_of_nonneg_right ba (mul_pos pq px).le]

end SquarePacking.SquareCovering.Sharp
