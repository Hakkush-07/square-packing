module

public import SquarePacking.Piercing.Planar.Overlap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Short right and obtuse triangles

After multiplying the overlap deficit by π it is a quadratic in the sides.
We use two upper bounds for it. The first uses only the longest side.
The second retains the product of the shorter sides, controlled by the
circumradius once the longest side exceeds 3/4.
-/

@[expose] public section
noncomputable section

open Real
namespace SquarePacking.Piercing.Planar

private theorem deficit_bound {a b c A : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₀ : 0 ≤ c) (hc : c ≤ 1) (hA : 0 < A)
    (hr : a * b * c ≤ 2 * √2 * A) (ho : a ^ 2 + b ^ 2 ≤ c ^ 2) :
    4 * (a + b - c) - a ^ 2 - b ^ 2 + c ^ 2 ≤ 1.35 + 3 * A := by
  have hs : a + b ≤ 1.42 * c := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [ho, sq_nonneg (a - b), sq_nonneg c]
  let D := 4 * (a + b - c) - a ^ 2 - b ^ 2 + c ^ 2
  have hd₁ : D ≤ 1.68 * c := by
    have h := mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ 8 - 1.42 * c - (a + b) by linarith only [hs, hc])
    unfold D
    linarith only [h, sq_nonneg (a - b), sq_nonneg c]
  by_cases h : c ≤ 3 / 4
  · exact hd₁.trans (by linarith only [h, hA])
  have hab : a * b ≤ 4 * A := by
    have h₂ : √2 ≤ 1.5 := sqrt_le_iff.mpr (by norm_num)
    linarith only [hr, mul_le_mul_of_nonneg_left (le_of_not_ge h) (mul_nonneg ha hb),
      mul_le_mul_of_nonneg_right h₂ hA.le]
  have hd₂ : D ≤ 0.71 + 2 * a * b := by
    have h' := mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ 4 - 1.42 * c - (a + b) by linarith only [hs, hc])
    unfold D
    linarith only [h', sq_nonneg c, sq_nonneg (c - 0.84)]
  change D ≤ _
  linarith only [hd₁, hd₂, hab, hc]

/-- A short right or obtuse triangle has a strict gap even when we use
the longest segment to bound the overlap of all three vertices. -/
theorem obtuse_gap {a b c A : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1)
    (hA : 0 < A) (hr : a * b * c ≤ 2 * √2 * A) (ho : a ^ 2 + b ^ 2 ≤ c ^ 2) :
    1 - √3 / 4 < A + g a + g b - g c := by
  have hb := ha.trans hab
  have hc₀ := hb.trans hbc
  have hd := deficit_bound ha hb hc₀ hc hA hr ho
  have hs : 1.73 ≤ √3 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hπ : 1.35 + 3 * A < π * (A + √3 / 4) := by
    linarith only [mul_le_mul pi_gt_d2.le hs (by norm_num) pi_pos.le,
      mul_le_mul_of_nonneg_right pi_gt_three.le hA.le]
  rw [g_short ha (hab.trans (hbc.trans hc)), g_short hb (hbc.trans hc), g_short hc₀ hc]
  field_simp
  linarith only [hd, hπ]

end SquarePacking.Piercing.Planar
