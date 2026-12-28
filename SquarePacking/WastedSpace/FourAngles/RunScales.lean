module

public import SquarePacking.WastedSpace.FourAngles.Crossing
public import SquarePacking.WastedSpace.FourAngles.Parameters
import Mathlib.Tactic.Linarith

/-! # Comparing the ordinary margin with the drift threshold -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame}

/-- Convert a bound on t into a bound on η without a fractional-power estimate. -/
theorem eta_of_slope {x : ℝ} (hx : 0 ≤ x) (h : 2 * f.t ≤ x ^ 8) : eta f ≤ x := by
  apply le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0) hx
  rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, eta_fourth]
  exact (Layer.p_sq f).trans h

theorem eta_small (small : f.t ≤ 1 / 100000000) : eta f ≤ 1 / 8 :=
  eta_of_slope (by norm_num) (by linarith only [small])

/-- A convenient comparison for summing the rounding errors in a run. -/
theorem slack_le (f : Frame) : slack f.t ≤ 2 * f.p * eta f ^ 2 := by
  have t : f.t ≤ f.p ^ 2 := by
    linarith only [f.psq, Layer.t_sq f, f.ht]
  have a : f.t ^ (3 / 4 : ℝ) ≤ f.p * eta f ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0)
      (mul_nonneg f.pnn (sq_nonneg _))
    rw [← Real.rpow_mul_natCast f.ht.le, show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, mul_pow, ← pow_mul, show (2 * 4 : ℕ) = 4 * 2 by decide, pow_mul,
      eta_fourth]
    linarith only [pow_le_pow_left₀ f.ht.le t 3]
  have b : 2 * f.p ≤ eta f ^ 2 := by
    have q := pow_le_pow_left₀ (eta_pos f).le (eta_le f) 2
    linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg (eta f)), eta_fourth f,
      sq_nonneg (eta f)]
  unfold slack
  linarith only [a,t,mul_le_mul_of_nonneg_left b f.pnn]

theorem slack_charge (small : f.t ≤ 1 / 100000000) :
    4 * slack f.t ≤ f.p * eta f := by
  have h := mul_le_mul_of_nonneg_left (eta_small small) (mul_nonneg f.pnn (eta_pos f).le)
  linarith only [h, slack_le f]

theorem before_bounds (small : f.t ≤ 1 / 100000000) {i : ℕ} (hi : i < firstReset f) :
    drift f i ≤ 1 / 5 ∧ middle (drift f i) f.p ≤ 2 * eta f := by
  have h := before_reset f hi
  unfold middle
  constructor <;> linarith only [h,eta_small small,p_le_eta f,f.pp,
    mul_nonneg (drift_nonneg f i) f.pnn]

theorem eta_mass (f : Frame) : 100 ≤ (f.m : ℝ) * eta f := by
  linarith only [f.mp,mul_le_mul_of_nonneg_left (p_le_eta f)
    (Nat.cast_nonneg (α := ℝ) f.m)]

end SquarePacking.WastedSpace.FourAngles
