module

public import SquarePacking.Piercing.Planar.Overlap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The small-area gap for long triangles

The product of the two shorter sides is controlled by the circumradius.
For their overlaps we can drop the truncations, since a segment of length
at most √2 cannot have both projections longer than one. For the longest
side we use the chord bound between one and √2.
-/

@[expose] public section
noncomputable section

open Real intervalIntegral
namespace SquarePacking.Piercing.Planar

private theorem untruncated {u v : ℝ} (h : u ^ 2 + v ^ 2 ≤ 2) :
    (1 - u) * (1 - v) ≤ overlap u v := by
  unfold overlap
  rcases le_or_gt u 1 with hu | hu
  · rw [max_eq_left (sub_nonneg.mpr hu)]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr hu)
  have hv : v ≤ 1 := by nlinarith only [h, hu]
  rw [max_eq_left (sub_nonneg.mpr hv)]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (sub_nonneg.mpr hv)

/-- The short-segment polynomial remains a lower bound all the way to √2. -/
theorem g_quadratic_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ √2) :
    1 - (4 * t - t ^ 2) / π ≤ g t := by
  let f := fun θ : ℝ => (1 - t * cos θ) * (1 - t * sin θ)
  let F := fun θ : ℝ => θ - t * sin θ + t * cos θ + (t * sin θ) ^ 2 / 2
  have hf : IntervalIntegrable f MeasureTheory.volume 0 (π / 2) :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  have hF : (∫ θ in (0 : ℝ)..π / 2, f θ) = F (π / 2) - F 0 := by
    apply integral_eq_sub_of_hasDerivAt _ hf
    intro θ _
    have s := (hasDerivAt_sin θ).const_mul t
    have c := (hasDerivAt_cos θ).const_mul t
    convert (((hasDerivAt_id' θ).sub s).add c).add ((s.pow 2).div_const 2) using 1
    norm_num [f]
    ring
  calc
    _ = (2 / π) * ∫ θ in (0 : ℝ)..π / 2, f θ := by
      rw [hF]
      simp only [F, sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero]
      field_simp
      ring
    _ ≤ g t := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply integral_mono_on pi_div_two_pos.le hf (overlap_integrable ..)
      intro θ _
      apply untruncated
      have hs := pow_le_pow_left₀ ht ht' 2
      rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
      linarith only [hs, congrArg (fun x : ℝ => t ^ 2 * x) (sin_sq_add_cos_sq θ)]

theorem g_chord_upper {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ √2) :
    g c ≤ g 1 * (2 - c ^ 2) := by
  have h₁ : 0 ≤ 2 - c ^ 2 := by
    have hs := pow_le_pow_left₀ (zero_le_one.trans hc) hc' 2
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
    exact sub_nonneg.mpr hs
  have h₂ : 0 ≤ c ^ 2 - 1 := by nlinarith only [hc]
  have h₃ : (c + 1) * (√2 - 1) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr (hc.trans hc')),
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h₄ : (2 - c ^ 2) * 1 + (c ^ 2 - 1) * √2 ≤ c := by
    linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hc)]
  have hh := g_convex.2 (Set.mem_univ 1) (Set.mem_univ (√2)) h₁ h₂ (by ring)
  simp only [smul_eq_mul, g_eq_zero_of_sqrt_two_le le_rfl, mul_zero, add_zero] at hh
  exact ((g_antitone h₄).trans hh).trans_eq (mul_comm ..)

variable {a b c A : ℝ}

private theorem two_shorter (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 1 < c) (hc' : c ≤ √2) (hA : 0 < A) (hr : a * b * c ≤ 2 * √2 * A) :
    0.7267 - 1.801 / c * A ≤ g a + g b := by
  have hc₀ := zero_lt_one.trans hc
  have pair : 2 - (4 + 2 * a * b) / π ≤ g a + g b := by
    have h₁ := g_quadratic_lower ha (hab.trans (hbc.trans hc'))
    have h₂ := g_quadratic_lower (ha.trans hab) (hbc.trans hc')
    field_simp at h₁ h₂ ⊢
    linarith only [h₁, h₂, sq_nonneg (2 - a - b)]
  have h₃ : 4 * √2 ≤ 1.801 * π := by
    have hs : √2 ≤ 1.4143 := sqrt_le_iff.mpr (by norm_num)
    linarith only [hs, pi_gt_d4]
  refine le_trans ?_ pair
  field_simp
  linarith only [hr, hc₀, mul_le_mul_of_nonneg_right h₃ hA.le,
    mul_le_mul_of_nonneg_right pi_gt_d4.le hc₀.le]

/-- The tangent to 1/c at c = 9/8 leaves a quadratic with positive minimum. -/
private theorem small_minimum (hc : 0 < c) :
    0.593 < 0.7267 - 0.0451 * (2 - c ^ 2) - (1.801 / c - 1) * (0.25 * c ^ 2 - 0.15) := by
  have h : 16 / 9 - 64 * c / 81 ≤ 1 / c := by
    rw [le_div_iff₀ hc]
    linarith only [sq_nonneg (8 * c - 9)]
  calc
    _ < 0.4865 + 0.2951 * c ^ 2 - 0.45025 * c + 0.27015 * (1 / c) := by
      linarith only [h, sq_nonneg (c - 358399 / 318708)]
    _ = _ := by field_simp; ring

theorem small_area_gap (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 1 < c) (hc' : c ≤ √2)
    (hA : 0 < A) (hr : a * b * c ≤ 2 * √2 * A)
    (hsmall : A ≤ 0.10 + 0.25 * (c ^ 2 - 1)) :
    0.593 < A + g a + g b - g c := by
  have hc₀ := zero_lt_one.trans hc
  have h₁ : g 1 ≤ 0.0451 := by
    rw [g_one]
    field_simp
    linarith only [pi_lt_d4]
  have h₂ : 0 ≤ 2 - c ^ 2 := by
    have hs := pow_le_pow_left₀ hc₀.le hc' 2
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
    exact sub_nonneg.mpr hs
  have h₃ : 0 ≤ 1.801 / c - 1 := by
    rw [sub_nonneg, le_div_iff₀ hc₀, one_mul]
    exact hc'.trans (sqrt_le_iff.mpr (by norm_num))
  linarith only [two_shorter ha hab hbc hc hc' hA hr, g_chord_upper hc.le hc',
    mul_le_mul_of_nonneg_right h₁ h₂, mul_le_mul_of_nonneg_left hsmall h₃, small_minimum hc₀]

end SquarePacking.Piercing.Planar
