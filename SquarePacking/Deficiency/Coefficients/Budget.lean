module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the four-wall estimate to the coefficient

The geometric input is the combined wall inequality of Section 17,
with u = √A and c the cost per unit of high-tilt variation.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Coefficients

theorem budget {L B H : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (total : L + B + H ≤ 4) : (L * B) ^ 3 * H ^ 2 ≤ (9 / 4 : ℝ) ^ 3 := by
  have h4 : 0 ≤ 4 - H := by linarith
  have pair : L * B ≤ (4 - H) ^ 2 / 4 := by
    nlinarith [sq_nonneg (L - B), pow_le_pow_left₀ (add_nonneg hl hb)
      (show L + B ≤ 4 - H by linarith) 2]
  have high : H * (4 - H) ^ 3 ≤ 27 := by
    nlinarith only [mul_nonneg (sq_nonneg (H - 1))
      (show 0 ≤ (H - 5) ^ 2 + 2 by positivity)]
  calc
    _ ≤ ((4 - H) ^ 2 / 4) ^ 3 * H ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pair 3) (sq_nonneg _)
    _ = (H * (4 - H) ^ 3) ^ 2 / 64 := by ring
    _ ≤ _ := by linarith only [pow_le_pow_left₀ (by positivity) high 2]

/-- Squared wall estimate for the choices with nonnegative right side. -/
def Walls (L B H Y c : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u ^ 3 * (c * H) ≤ 256 / 5 →
    5 / 6 * Y * u ^ 2 * (32 / 5 - u ^ 3 * (c * H) / 8) ^ 2 ≤ L * B

private theorem high_pos {L B H Y c : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (hy : 0 < Y) (wall : Walls L B H Y c) : 0 < H := by
  by_contra! h
  obtain rfl := le_antisymm h hh
  let u := L * B / Y + 1
  have hu : 1 ≤ u := by unfold u; exact le_add_of_nonneg_left (by positivity)
  have t := wall u (by linarith) (by norm_num)
  have e : Y * u = L * B + Y := by unfold u; field_simp
  norm_num at t
  nlinarith only [t, e, hy, mul_nonneg hl hb,
    mul_le_mul_of_nonneg_left (show u ≤ u ^ 2 by nlinarith) hy.le]

/-- Optimize the wall scale after fixing the three budgets. This deduction
works for either cost coefficient and does not assume a limiting deficiency. -/
theorem coefficient {L B H Y C c : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (total : L + B + H ≤ 4) (hy : 0 < Y) (scale : Y ^ 3 * C ^ 8 = 1) (hc : 0 < c)
    (wall : Walls L B H Y c) :
    (128 / 15 : ℝ) ^ 3 * (64 / (5 * c)) ^ 2 ≤ C ^ 8 := by
  have hp := high_pos hl hb hh hy wall
  let u := (64 / (5 * (c * H))) ^ (((3 : ℕ) : ℝ)⁻¹)
  have hu : 0 < u := by unfold u; positivity
  have cube : u ^ 3 * (c * H) = 64 / 5 := by
    unfold u
    rw [Real.rpow_inv_natCast_pow (by positivity) (by decide : 3 ≠ 0)]
    field_simp
  have test := wall u hu (by linarith)
  rw [cube] at test
  have core : 96 / 5 * Y * u ^ 2 ≤ L * B := by linarith only [test]
  have eq : u ^ 3 * H = 64 / (5 * c) := by
    rw [eq_div_iff (by positivity)]
    linarith only [cube]
  apply le_of_mul_le_mul_right _ (show 0 < (9 / 4 : ℝ) ^ 3 by norm_num)
  calc
    _ = (96 / 5 * Y * u ^ 2) ^ 3 * H ^ 2 * C ^ 8 := by
      rw [← eq]
      conv_lhs => rw [← mul_one ((128 / 15 : ℝ) ^ 3), ← scale]
      ring
    _ ≤ (L * B) ^ 3 * H ^ 2 * C ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) core 3) (sq_nonneg _)) (by positivity)
    _ ≤ _ := by
      rw [mul_comm (C ^ 8)]
      exact mul_le_mul_of_nonneg_right (budget hl hb hh total) (by positivity)

end SquarePacking.Deficiency.Coefficients
