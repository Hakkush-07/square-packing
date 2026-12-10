module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The moment estimate for a near-central hyperplane section

For an even unimodal marginal written as a mixture of uniforms on `[-r,r]`,
`outsideFraction` is the fraction outside the asymmetric interval `[-p,a-p]`.
The second moment of the mixing radius suffices for the near-central estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace SquarePacking.HypercubePacking.SectionProfile

def outsideFraction (a p r : ℝ) : ℝ :=
  if r ≤ p then 0 else if r ≤ a - p then (1 - p/r) / 2 else 1 - a/(2*r)

private theorem small_width_majorant {a p r : ℝ} (ha : 0 < a) (hp : a / 4 ≤ p) :
    outsideFraction a p r ≤ 1 / 4 + r ^ 2 / (4 * a ^ 2) := by
  unfold outsideFraction
  split_ifs with h h'
  · positivity
  · have hr' : 0 < r := by linarith
    apply (mul_le_mul_iff_right₀ (show 0 < 4 * r * a ^ 2 by positivity)).mp
    field_simp
    by_cases hra : r ≤ a
    · nlinarith only [mul_nonneg (sq_nonneg (r - a/2)) (show 0 ≤ r+a by linarith),
        mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hra),
        mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hp)]
    · nlinarith only [mul_nonneg (mul_nonneg hr'.le (show 0 ≤ r+a by linarith))
        (sub_nonneg.mpr (le_of_not_ge hra)), mul_nonneg (sq_nonneg a) (by linarith : 0 ≤ p)]
  · have hr' : 0 < r := by linarith
    apply (mul_le_mul_iff_right₀ (show 0 < 4 * r * a ^ 2 by positivity)).mp
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg (r-a)) (show 0 ≤ r+2*a by linarith)]

private theorem large_width_majorant {a p r : ℝ} (ha : 2 / 3 ≤ a) (hp : 5 / 24 ≤ p) :
    outsideFraction a p r ≤ 2 * r ^ 2 := by
  unfold outsideFraction
  split_ifs with h h'
  · positivity
  · have hr : 0 < r := by linarith
    have hpp : 1 ≤ 27 * p^2 := by
      nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 5/24) hp]
    apply (mul_le_mul_iff_right₀ (show 0 < 2*r by positivity)).mp
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg (2*r-3*p)) (show 0 ≤ r+3*p by linarith),
      mul_nonneg (sub_nonneg.mpr hpp) (show 0 ≤ r-p by linarith)]
  · have hr : 0 < r := by linarith
    have haa : 8 ≤ 27 * a^2 := by
      nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2/3) ha]
    apply (mul_le_mul_iff_right₀ (show 0 < 2*r by positivity)).mp
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg (4*r-3*a)) (show 0 ≤ 2*r+3*a by linarith),
      mul_nonneg (sub_nonneg.mpr haa) (show 0 ≤ 2*r-a by linarith)]

/-- For offsets of at most `1/8` and longest normal component `a ≥ 1/2`, the
mean fraction outside the projected band is at most `1-a`. -/
theorem near_central_tail {μ : Measure ℝ} [IsProbabilityMeasure μ] {a s : ℝ}
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1 / 8)
    (hi : Integrable (fun r : ℝ => r^2) μ)
    (hm : ∫ r : ℝ, r^2 ∂μ = (1-a^2)/4) :
    ∫ r : ℝ, outsideFraction a (a/2-s) r ∂μ ≤ 1 - a := by
  let p := a/2-s
  have hp : 0 < p := by dsimp [p]; linarith
  have hp' : p ≤ a/2 := by dsimp [p]; linarith
  have hf : Integrable (outsideFraction a p) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold outsideFraction
      exact Measurable.ite measurableSet_Iic measurable_const
        (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop))
    · filter_upwards with r
      rw [Real.norm_eq_abs, abs_le]
      unfold outsideFraction
      split_ifs with h h'
      · norm_num
      · have rr : 0 < r := by linarith
        have hh : p/r ≤ 1 := (div_le_one rr).mpr (le_of_not_ge h)
        constructor <;> linarith [div_nonneg hp.le rr.le]
      · have rr : 0 < 2*r := by linarith
        have hh : a/(2*r) ≤ 1 := (div_le_one rr).mpr (by linarith)
        constructor <;> linarith [div_nonneg (by linarith : 0 ≤ a) rr.le]
  rcases le_total a (2/3) with hlo | hhi
  · let b := 4 * a^2
    have hb : 0 < b := by dsimp [b]; positivity
    have h := integral_mono_ae hf ((integrable_const (1/4 : ℝ)).add (hi.div_const b))
      (show ∀ᵐ r ∂μ, outsideFraction a p r ≤ 1/4 + r^2/b from ae_of_all _ fun _ =>
        small_width_majorant (by linarith) (by dsimp [p]; linarith))
    change (∫ r, outsideFraction a p r ∂μ) ≤ ∫ r : ℝ, 1/4 + r^2/b ∂μ at h
    rw [integral_add (integrable_const _) (hi.div_const b), integral_div b (fun r : ℝ => r^2),
      integral_const,
      probReal_univ, one_smul, hm] at h
    apply h.trans
    apply (mul_le_mul_iff_left₀ hb).mp
    dsimp [b]
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hlo))
      (show 0 ≤ 16*a+17/3 by linarith), ha, hlo]
  · have h := integral_mono_ae hf (hi.const_mul 2)
      (ae_of_all _ fun r => large_width_majorant (r := r) hhi (by dsimp [p]; linarith))
    rw [integral_const_mul, hm] at h
    nlinarith [sq_nonneg (1-a)]

end SquarePacking.HypercubePacking.SectionProfile
