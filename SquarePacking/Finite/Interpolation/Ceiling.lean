module

public import SquarePacking.Finite.Interpolation.Steps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Maximum area correction obtainable from one periodic profile -/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite.Interpolation.Board

variable {b : Board} {t n : ℝ}

/-- The cost of rotation is nonnegative, and the final rescaling can only
decrease the contracted side. Here 2 q ≤ L - w means q ≤ wall depth. -/
theorem correction_ceiling (depth : 2 * b.q ≤ b.L - b.w) (ht : 0 ≤ t) (hu : t < 1) :
    b.side t ^ 2 - b.price t ≤ b.L ^ 2 - b.u := by
  have hw := b.W_pos
  have hr := b.ramp
  have hp := sub_pos.mpr hu
  have hL : 0 < b.L - t * b.W := by nlinarith [b.W_lt]
  have ht' : 0 ≤ b.turn t := by
    rw [b.turn_eq]
    exact add_nonneg (mul_nonneg (by unfold jumpRate; positivity) (b.variation _))
      (mul_nonneg (by unfold lineRate; positivity) (b.remainder _))
  have hb := b.beta_pos
  have side_le : b.side t ≤ b.L - t * b.W := div_le_self hL.le
    (le_add_of_nonneg_right (by positivity))
  have pos : 0 ≤ b.side t := by unfold side; positivity
  unfold price rate
  linarith only [pow_le_pow_left₀ pos side_le 2, mul_nonneg ht ht',
    mul_le_mul_of_nonneg_left depth (mul_nonneg ht hw.le)]

/-- Applies to the initial trial, any iterate and also the uncontracted board. -/
theorem trial_ceiling (depth : 2 * b.q ≤ b.L - b.w) (ht : 0 ≤ t) (hu : t < 1)
    (hn : b.price t ≤ n) : b.side t ^ 2 - n ≤ b.L ^ 2 - b.u :=
  (sub_le_sub_left hn _).trans (correction_ceiling depth ht hu)

/-- The affine bound lies on the chord between the original and trial sides.
Convexity of the square gives the same ceiling. -/
theorem affine_ceiling (depth : 2 * b.q ≤ b.L - b.w) (ht : 0 ≤ t) (hu : t < 1)
    (lo : b.price t < n) (hi : n < b.u) :
    (b.L - (b.u - n) / (b.u - b.price t) * (b.L - b.side t)) ^ 2 - n ≤
      b.L ^ 2 - b.u := by
  let a := (b.u - n) / (b.u - b.price t)
  have hd := sub_pos.mpr (lo.trans hi)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hi.le) hd.le
  have le : a ≤ 1 := (div_le_one hd).mpr (by linarith)
  have cost : a * (b.u - b.price t) = b.u - n := div_mul_cancel₀ _ hd.ne'
  change (b.L - a * (b.L - b.side t)) ^ 2 - n ≤ _
  linarith only [cost, mul_le_mul_of_nonneg_left (correction_ceiling depth ht hu) ha,
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr le)) (sq_nonneg (b.L - b.side t))]

/-- Once the core reduction is active, extension by j periods has affine
area savings. u is the base mass before this reduction. -/
theorem extension_savings (L u strip density depth j : ℝ) :
    (L + j) ^ 2 - (u + 2 * j * strip + j ^ 2 * density -
        (density - 1) * (L + j - 2 * depth - 2.830) ^ 2) =
      L ^ 2 - u + (density - 1) * (L - 2 * depth - 2.830) ^ 2 +
        2 * j * (L - strip + (density - 1) * (L - 2 * depth - 2.830)) := by
  ring

end SquarePacking.Finite.Interpolation.Board
