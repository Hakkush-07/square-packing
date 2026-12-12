module

public import SquarePacking.Piercing.Planar.Triangle.Curves
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! # The comparison above the isosceles area

Subtract the two squared areas in Heron's formula. Once the difference is
positive, replacing c by b on the right gives a lower bound. Factoring the
result isolates the contribution of the shortest side. When a is below one,
its overlap gain covers the loss in this term.
-/

@[expose] public section
noncomputable section

open Real
namespace SquarePacking.Piercing.Planar

variable {a b c A : ℝ}

private def gain (a b : ℝ) :=
  (b ^ 4 - 1) + (a ^ 2 - 1) * (4 * b ^ 2 - a ^ 2 - 1)

/-- The large-area hypothesis gives b > 1 and a lower bound on A − H. -/
private theorem large_facts (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 1 < c) (hc' : c ≤ √2) (hA : 0 < A) (hh : Heron a b c A)
    (large : H (c ^ 2 - 1) < A) :
    1 < b ∧ gain a b ≤ 8 * (a * b + 1) * (A - H (c ^ 2 - 1)) := by
  have hb := ha.trans hab
  have h₀ : 0 ≤ c ^ 2 - 1 := by
    linarith only [pow_le_pow_left₀ zero_le_one hc.le 2]
  have h₁ : c ^ 2 - 1 ≤ 1 := by
    have h := pow_le_pow_left₀ (hb.trans hbc) hc' 2
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith only [h]
  let t := H (c ^ 2 - 1)
  have ht : 0 < t := H_pos h₀ h₁
  have tsq : 16 * t ^ 2 = c ^ 2 * (4 - c ^ 2) := by
    unfold t
    linarith only [H_sq h₀ h₁]
  have hi : t ≤ 1 / 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [tsq, sq_nonneg (c ^ 2 - 2)]
  have diff : 16 * (A ^ 2 - t ^ 2) =
      2 * c ^ 2 * (a ^ 2 + b ^ 2 - 2) - (a ^ 2 - b ^ 2) ^ 2 := by
    unfold Heron at hh
    linarith only [hh, tsq]
  have hsum : 2 < a ^ 2 + b ^ 2 := by
    by_contra! h
    linarith only [diff, mul_pos (sub_pos.mpr large) (add_pos hA ht),
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) (sub_nonpos.mpr h),
      sq_nonneg (a ^ 2 - b ^ 2)]
  constructor
  · by_contra! h
    linarith only [hsum, pow_le_pow_left₀ ha hab 2, pow_le_pow_left₀ hb h 2]
  calc
    gain a b ≤ 16 * (A ^ 2 - t ^ 2) := by
      unfold gain
      linarith only [diff, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbc 2)
        (sub_nonneg.mpr hsum.le)]
    _ ≤ 8 * (a * b + 1) * (A - t) := by
      have upper : 2 * (A + t) ≤ a * b + 1 := by linarith only [hi, hh.area_le ha hb]
      linarith only [mul_le_mul_of_nonneg_right upper (show 0 ≤ A - t from sub_nonneg.mpr large.le)]

theorem one_lt_b_of_large (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 1 < c) (hc' : c ≤ √2) (hh : Heron a b c A) (large : H (c ^ 2 - 1) < A) :
    1 < b :=
  (large_facts ha hab hbc hc hc' (lt_of_le_of_lt (by unfold H; positivity) large) hh large).1

private theorem both_long (ha : 1 ≤ a) (hab : a ≤ b) :
    2 * (a * b + 1) * (a - 1 + (b - 1)) ≤ gain a b := by
  have hb := ha.trans hab
  have hsq := pow_le_pow_left₀ zero_le_one hb 2
  have hcoef : 2 * b * (b - 1) + 2 * (a * b + 1) ≤
      (a + 1) * (4 * b ^ 2 - a ^ 2 - 1) := by
    have h₁ : 3 * b ^ 2 - 1 ≤ 4 * b ^ 2 - a ^ 2 - 1 := by
      linarith only [pow_le_pow_left₀ (zero_le_one.trans ha) hab 2]
    have h₂ := mul_le_mul (by linarith only [ha] : 2 ≤ a + 1) h₁
      (by linarith only [hsq]) (by linarith only [ha])
    linarith only [h₂, hsq, hb, mul_le_mul_of_nonneg_right hab (zero_le_one.trans hb)]
  unfold gain
  linarith only [sq_nonneg (b ^ 2 - 1), mul_le_mul_of_nonneg_left hcoef (sub_nonneg.mpr ha)]

/-- The slack splits into three nonnegative products on [0,1] × [1,√2].
The constants use b ≥ 0.7 b² and 1 / π ≥ 5/16. -/
private theorem short_coefficient (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ √2) :
    (a + 1) * (4 * b ^ 2 - a ^ 2 - 1) ≤ 2.5 * (a * b + 1) * (3 - a) := by
  have hb₂ := pow_le_pow_left₀ hb hb' 2
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hb₂
  have rem : 0 ≤ b - 0.7 * b ^ 2 := by
    have up : b ≤ 10 / 7 := le_of_sq_le_sq (by linarith only [hb₂]) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left up hb]
  have h₁ := mul_nonneg (mul_nonneg ha (by linarith only [ha'] : 0 ≤ 3 - a)) rem
  have h₂ := mul_nonneg
    (by linarith only [ha', sq_nonneg a] : 0 ≤ 4 - 1.25 * a + 1.75 * a ^ 2)
    (sub_nonneg.mpr hb₂)
  have h₃ := mul_nonneg (sub_nonneg.mpr ha')
    (by linarith only [ha, mul_nonneg ha (sub_nonneg.mpr ha')] : 0 ≤ 0.5 + 1.5 * a - a ^ 2)
  linarith only [h₁, h₂, h₃]

private theorem short_gain (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 1 ≤ b) (hb' : b ≤ √2) :
    2 * (a * b + 1) * (b - 1) ≤ gain a b + 8 * (a * b + 1) * (g a - g 1) := by
  have hb₀ := zero_le_one.trans hb
  have loss := mul_le_mul_of_nonneg_left (short_coefficient ha ha' hb₀ hb') (sub_nonneg.mpr ha')
  have pay : (1 - a) * (3 - a) * (5 / 16) ≤ g a - g 1 := by
    have eq : g a - g 1 = (1 - a) * (3 - a) / π := by rw [g_short ha ha', g_one]; ring
    rw [eq, le_div_iff₀ pi_pos]
    have pos : 0 ≤ (1 - a) * (3 - a) :=
      mul_nonneg (sub_nonneg.mpr ha') (by linarith only [ha'])
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [pi_lt_d4] : π ≤ 3.2) pos]
  unfold gain
  linarith only [loss, mul_le_mul_of_nonneg_left pay (by positivity : 0 ≤ a * b + 1),
    mul_nonneg (mul_nonneg hb₀ (sub_nonneg.mpr ha')) (sub_nonneg.mpr hb),
    sq_nonneg (b ^ 2 - 1)]

/-- Compare a large triangle with the isosceles reference triangle by
charging a quarter of each positive side excess to the gain in J. -/
theorem large_comparison (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 1 < c) (hc' : c ≤ √2) (hA : 0 < A) (hh : Heron a b c A)
    (large : H (c ^ 2 - 1) < A) :
    J (H (c ^ 2 - 1)) + max (a - 1) 0 / 4 + max (b - 1) 0 / 4 ≤
      J A + (if a < 1 then g a - g 1 else 0) := by
  obtain ⟨hb, h⟩ := large_facts ha hab hbc hc hc' hA hh large
  have pos : 0 < a * b + 1 := by positivity
  have hF : F A ≤ F (H (c ^ 2 - 1)) := by
    unfold F
    exact pow_le_pow_left₀ (le_max_right ..)
      (max_le_max (sub_le_sub_left (sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left large.le (by norm_num : (0 : ℝ) ≤ 2))) 1) le_rfl) 2
  rw [J, J, max_eq_left (sub_nonneg.mpr hb.le)]
  by_cases hs : a < 1
  · rw [ite_eq_left hs, max_eq_right (sub_nonpos.mpr hs.le)]
    have hh' : (b - 1) / 4 ≤ A - H (c ^ 2 - 1) + (g a - g 1) := by
      apply le_of_mul_le_mul_left _ pos
      linarith only [h, short_gain ha hs.le hb.le (hbc.trans hc')]
    linarith only [hh', hF]
  · rw [ite_eq_right hs, max_eq_left (sub_nonneg.mpr (le_of_not_gt hs))]
    have hh' : (a - 1 + (b - 1)) / 4 ≤ A - H (c ^ 2 - 1) := by
      apply le_of_mul_le_mul_left _ pos
      linarith only [h, both_long (le_of_not_gt hs) hab]
    linarith only [hh', hF]

end SquarePacking.Piercing.Planar
