module

public import SquarePacking.Piercing.Planar.Triangle.Minorants.Tangent
import SquarePacking.Piercing.Planar.Triangle.Eliminate.Cubic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rational bounds for the planar overlap

Round down the tangents at the squares of 1/4, 2/5 and 3/5. For the
third tangent we use arctan(3/5) = π/4 − arctan(1/4) to keep all
arctangent estimates close to zero.
-/

@[expose] public section
noncomputable section

open Real Set
namespace SquarePacking.Piercing.Planar

private theorem arctan_lower {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 3 / 3 + z ^ 5 / 5 - z ^ 7 / 7 ≤ arctan z := by
  let f (x : ℝ) := arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7)
  have hd (x : ℝ) : HasDerivAt f (x ^ 8 / (1 + x ^ 2)) x := by
    have hi := hasDerivAt_id' x
    convert (hasDerivAt_arctan x).sub (((hi.sub ((hi.pow 3).div_const 3)).add
      ((hi.pow 5).div_const 5)).sub ((hi.pow 7).div_const 7)) using 1
    norm_num
    field_simp
    ring
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hd fun x => by
    change (0 : ℝ) ≤ x ^ 8 / (1 + x ^ 2)
    positivity
  simpa [f, sub_nonneg] using hm hz

theorem G_first {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0.042 - 0.169 * x ≤ G x := by
  apply (mul_le_mul_iff_right₀ pi_pos).mp
  refine le_trans ?_ (G_tangent hx hx' (u := 1 / 4) (by norm_num) (by norm_num))
  linarith only [arctan_remainder_bound (by norm_num : (0 : ℝ) ≤ 1 / 4),
    pi_gt_d6, mul_le_mul_of_nonneg_right pi_gt_d6.le hx, hx]

theorem G_second {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0.0346 - 0.099 * x ≤ G x := by
  apply (mul_le_mul_iff_right₀ pi_pos).mp
  refine le_trans ?_ (G_tangent hx hx' (u := 2 / 5) (by norm_num) (by norm_num))
  linarith only [arctan_remainder_bound (by norm_num : (0 : ℝ) ≤ 2 / 5),
    pi_gt_d6, mul_le_mul_of_nonneg_right pi_gt_d6.le hx, hx]

theorem G_third {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0.0196 - 0.038 * x ≤ G x := by
  have h := arctan_add (show (3 / 5 : ℝ) * (1 / 4) < 1 by norm_num)
  rw [show (3 / 5 + 1 / 4 : ℝ) / (1 - 3 / 5 * (1 / 4)) = 1 by norm_num, arctan_one] at h
  apply (mul_le_mul_iff_right₀ pi_pos).mp
  refine le_trans ?_ (G_tangent hx hx' (u := 3 / 5) (by norm_num) (by norm_num))
  linarith only [h, arctan_lower (by norm_num : (0 : ℝ) ≤ 1 / 4),
    pi_lt_d6, mul_le_mul_of_nonneg_right pi_gt_d6.le hx, hx]

theorem G_quarter : G 0.25 < 0.013 := by
  apply (mul_lt_mul_iff_right₀ pi_pos).mp
  rw [G_formula (by norm_num) (by norm_num),
    show √(0.25 : ℝ) = 0.5 by
      rw [show (0.25 : ℝ) = 0.5 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  linarith only [arctan_lower (by norm_num : (0 : ℝ) ≤ 0.5), pi_lt_d6]

theorem G_half : G 0.5 < 0.009 := by
  have h := G_convex.2 (show (0.25 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
  simp only [smul_eq_mul, G_one] at h
  rw [show (2 / 3 * 0.25 + 1 / 3 * 1 : ℝ) = 0.5 by norm_num] at h
  linarith only [h, G_quarter]

/-- The second tangent alone controls the overlap drop along an active edge. -/
theorem g_charge_gap {t : ℝ} (ht : 1 < t) (ht' : t ≤ 1.2) :
    g 1 - 1 / 80 < g t + (t - 1) / 4 := by
  have h := G_second (x := t ^ 2 - 1) (by nlinarith) (by nlinarith)
  rw [G, add_sub_cancel, sqrt_sq (by linarith : 0 ≤ t)] at h
  have hg : g 1 < 0.046 := by
    rw [g_one]
    field_simp
    linarith only [pi_lt_d6]
  linarith only [h, hg, ht, mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr ht')]

end SquarePacking.Piercing.Planar
