module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A cubic estimate for the long-segment overlap

The error in the rational lower bound for z − arctan z has a nonnegative
derivative. For z² = b² − 1 ≤ 1 this bound dominates the maximum of
2w(b−1) − w³/b over all w ≥ 0.
-/

@[expose] public section
noncomputable section

open Real
namespace SquarePacking.Piercing.Planar

theorem arctan_remainder_bound {z : ℝ} (hz : 0 ≤ z) :
    5 * z ^ 3 / (15 + 9 * z ^ 2) ≤ z - arctan z := by
  let f (x : ℝ) := x - arctan x - 5 * x ^ 3 / (15 + 9 * x ^ 2)
  have hd (x : ℝ) : HasDerivAt f
      (36 * x ^ 6 / ((1 + x ^ 2) * (15 + 9 * x ^ 2) ^ 2)) x := by
    have hi := hasDerivAt_id' x
    have hn := (hi.pow 3).const_mul 5
    have he := ((hi.pow 2).const_mul 9).const_add 15
    have h : 15 + 9 * x ^ 2 ≠ 0 := by positivity
    convert (hi.sub (hasDerivAt_arctan x)).sub (hn.div he h) using 1
    norm_num
    field_simp
    ring
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hd fun x => by
    change (0 : ℝ) ≤ 36 * x ^ 6 / ((1 + x ^ 2) * (15 + 9 * x ^ 2) ^ 2)
    positivity
  have h := hm hz
  simpa [f, sub_nonneg] using h

private theorem cubic_max {b w y : ℝ} (hb : 0 < b) (hw : 0 ≤ w) (hy : 0 ≤ y)
    (he : y ^ 2 = 2 * b * (b - 1) / 3) :
    2 * w * (b - 1 - w ^ 2 / (2 * b)) ≤ 4 / 3 * y * (b - 1) := by
  have h := mul_nonneg (sq_nonneg (w - y)) (show 0 ≤ w + 2 * y by positivity)
  field_simp
  linarith only [h, congrArg (fun x : ℝ => x * w) he, congrArg (fun x : ℝ => x * y) he]

private theorem cubic_height {b y z : ℝ} (hb : 1 ≤ b) (hz : 0 ≤ z)
    (he : y ^ 2 = 2 * b * (b - 1) / 3) (hf : z ^ 2 = b ^ 2 - 1) :
    4 / 3 * y * (b - 1) ≤ 5 * z ^ 3 / 12 := by
  have h₁ : 8 * b ≤ (1 + b) ^ 3 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b ^ 2 + 4 * b - 1 by nlinarith)]
  have h₂ : 0 ≤ (b - 1) ^ 3 := pow_nonneg (sub_nonneg.mpr hb) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, he]
  linarith only [mul_le_mul_of_nonneg_right h₁ h₂,
    mul_nonneg (zero_le_one.trans hb) h₂, congrArg (fun x : ℝ => x ^ 3) hf]

theorem cubic_le_arctan {b w : ℝ} (hb : 1 ≤ b) (hb' : b ≤ √2) (hw : 0 ≤ w) :
    2 * w * (b - 1 - w ^ 2 / (2 * b)) ≤
      2 * (√(b ^ 2 - 1) - arctan (√(b ^ 2 - 1))) := by
  let z := √(b ^ 2 - 1)
  let y := √(2 * b * (b - 1) / 3)
  have hb₀ := zero_lt_one.trans_le hb
  have he : y ^ 2 = 2 * b * (b - 1) / 3 := sq_sqrt (by have := sub_nonneg.mpr hb; positivity)
  have hf : z ^ 2 = b ^ 2 - 1 := sq_sqrt (by nlinarith)
  have hz : 0 ≤ z := sqrt_nonneg _
  have hz' : z ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ hb₀.le hb' 2
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith only [h, hf]
  refine (cubic_max hb₀ hw (sqrt_nonneg _) he).trans ((cubic_height hb hz he hf).trans ?_)
  have h := div_le_div_of_nonneg_left (show 0 ≤ 5 * z ^ 3 by positivity)
    (show 0 < 15 + 9 * z ^ 2 by positivity) (show 15 + 9 * z ^ 2 ≤ 24 by linarith)
  change 5 * z ^ 3 / 12 ≤ 2 * (z - arctan z)
  linarith only [h.trans (arctan_remainder_bound hz)]

end SquarePacking.Piercing.Planar
