module

public import SquarePacking.Finite.Goebel.Upper
import SquarePacking.WastedSpace.OrientationThreshold
import Mathlib.Tactic.Linarith

/-! # Sharpness of the uniform side bounds

Along the counts k²+1, the distance from k to the area bound is at
most 1/(2k). Subtracting it preserves the first-tile lower bounds up
to a constant factor.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel

open Filter Real WastedSpace WastedSpace.CompressionAngles WastedSpace.NonintegerOptima

private theorem gap {f : ℕ → ℝ} {a c : ℝ} (ha : 0 < a) (half : 2 * a < 1) (hc : 0 < c)
    (cost : ∀ k : ℕ, 1 ≤ k → c * (k : ℝ) ^ (-(2 * a)) ≤ f (k ^ 2 + 1) - k) :
    ∀ᶠ k : ℕ in atTop, let n : ℕ := k ^ 2 + 1
      c / 2 / (n : ℝ) ^ a ≤ f n - √n := by
  have grow := (tendsto_rpow_atTop (sub_pos.mpr half)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, grow.eventually_ge_atTop (1 / c)] with k hk large
  let n : ℕ := k ^ 2 + 1
  have kp : 0 < (k : ℝ) := by positivity
  have eq : (n : ℝ) = (k : ℝ) ^ 2 + 1 := by simp [n]
  have root : √n - k ≤ 1 / (2 * k) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_sqrt (Nat.cast_nonneg n), eq, sq_nonneg (√n - k)]
  have powers : (k : ℝ) ^ (2 * a) ≤ (n : ℝ) ^ a := by
    calc
      _ = ((k : ℝ) ^ 2) ^ a := by rw [← rpow_natCast_mul kp.le]; norm_num
      _ ≤ _ := rpow_le_rpow (by positivity) (by linarith) ha.le
  change 1 / c ≤ (k : ℝ) ^ (1 - 2 * a) at large
  rw [rpow_sub kp, rpow_one, div_le_div_iff₀ hc (by positivity), one_mul] at large
  have small : 1 / (2 * (k : ℝ)) ≤ c / 2 / (k : ℝ) ^ (2 * a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [large]
  have lower := cost k hk
  rw [rpow_neg kp.le, ← div_eq_mul_inv] at lower
  apply (div_le_div_of_nonneg_left (half_pos hc).le (by positivity) powers).trans
  change c / 2 / (k : ℝ) ^ (2 * a) ≤ f n - √n
  change c / (k : ℝ) ^ (2 * a) ≤ f n - k at lower
  rw [div_right_comm] at small ⊢
  linarith only [small, root, lower]

/-- Both error exponents are attained up to constants on the same
sequence. The second lower bound even allows arbitrary rotations. -/
theorem sharp :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, let n : ℕ := k ^ 2 + 1
      c / (n : ℝ) ^ (1 / 6 : ℝ) ≤ side 2 n - √n ∧
      c / (n : ℝ) ^ (1 / 5 : ℝ) ≤ minimumSide n - √n := by
  obtain ⟨b, bp, two⟩ := two_orientation_first_lower
  obtain ⟨d, dp, free⟩ := minimumSide_one_more_two_fifths
  have cp : 0 < min b d := lt_min bp dp
  refine ⟨min b d / 2, half_pos cp, Filter.Eventually.and ?_ ?_⟩
  · apply gap (a := 1 / 6) (f := side 2) (by norm_num) (by norm_num) cp
    intro k hk
    obtain ⟨hl, P, angles⟩ := side_attained (by decide : 1 ≤ 2) (k ^ 2 + 1)
    rw [show 2 * (1 / 6 : ℝ) = 1 / 3 by norm_num]
    exact (mul_le_mul_of_nonneg_right (min_le_left b d) (by positivity)).trans
      (two hk (by omega) P hl angles)
  · apply gap (a := 1 / 5) (f := minimumSide) (by norm_num) (by norm_num) cp
    intro k hk
    rw [show 2 * (1 / 5 : ℝ) = 2 / 5 by norm_num]
    exact (mul_le_mul_of_nonneg_right (min_le_right b d) (by positivity)).trans (free k hk)

end SquarePacking.Goebel
