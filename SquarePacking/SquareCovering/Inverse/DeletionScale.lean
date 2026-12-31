module

public import SquarePacking.SquareCovering.Profile.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scaling the covering profile below a square count -/

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace SquarePacking.SquareCovering

/-- Scale of the unused tile area for a cover with k² - m tiles in
the range k^(3/8) ≤ m ≤ k. Real arguments also allow the transition
itself to serve as a comparison point. -/
def deletionScale (k m : ℝ) : ℝ :=
  max ((k * m) ^ (3 / 11 : ℝ)) (k ^ (1 / 5 : ℝ) * m ^ (2 / 5 : ℝ))

namespace Inverse

variable {k m L δ : ℝ}

theorem scale_nonneg (hk : 0 ≤ k) (hm : 0 ≤ m) : 0 ≤ deletionScale k m := by
  unfold deletionScale
  positivity

theorem profile_form (hl : 0 ≤ L) (hd : 0 ≤ δ) :
    envelope L δ = min (L * δ) (deletionScale L (L * δ)) := by
  unfold envelope deletionScale
  rw [← mul_assoc, ← sq, Real.mul_rpow (sq_nonneg _) hd,
    ← Real.rpow_natCast_mul hl, Real.mul_rpow hl hd, ← mul_assoc,
    ← Real.rpow_add_of_nonneg hl (by norm_num) (by norm_num)]
  norm_num

private theorem first_pow (hk : 0 ≤ k) (hm : 0 ≤ m) :
    ((k * m) ^ (3 / 11 : ℝ)) ^ 11 = (k * m) ^ 3 := by
  rw [← Real.rpow_mul_natCast (mul_nonneg hk hm)]
  norm_num

private theorem second_pow (hk : 0 ≤ k) (hm : 0 ≤ m) :
    (k ^ (1 / 5 : ℝ) * m ^ (2 / 5 : ℝ)) ^ 5 = k * m ^ 2 := by
  rw [mul_pow, ← Real.rpow_mul_natCast hk, ← Real.rpow_mul_natCast hm]
  norm_num

/-- Increasing k by a factor a and m by a factor a² increases the
larger of the two nonlinear terms by at most a. -/
theorem rescale {a x y : ℝ} (ha : 1 ≤ a) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (kx : x ≤ a * k) (my : y ≤ a ^ 2 * m) :
    deletionScale x y ≤ a * deletionScale k m := by
  have pa := zero_lt_one.trans_le ha
  unfold deletionScale
  rw [mul_max_of_nonneg _ _ pa.le]
  apply max_le_max
  · apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) (by positivity)
    rw [first_pow hx hy, mul_pow a, first_pow hk hm]
    calc
      _ ≤ (a * k * (a ^ 2 * m)) ^ 3 := by gcongr
      _ = a ^ 9 * (k * m) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide)) (by positivity)
  · apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    rw [second_pow hx hy, mul_pow a, second_pow hk hm]
    calc
      _ ≤ a * k * (a ^ 2 * m) ^ 2 := by gcongr
      _ = _ := by ring

theorem scale_le_count (hk : 1 ≤ k) (hm : k ^ (3 / 8 : ℝ) ≤ m) : deletionScale k m ≤ m := by
  have pk := zero_lt_one.trans_le hk
  have pm := (Real.rpow_pos_of_pos pk _).trans_le hm
  unfold deletionScale
  apply max_le
  · have power := pow_le_pow_left₀ (by positivity) hm 8
    rw [← Real.rpow_mul_natCast pk.le] at power
    norm_num at power
    apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) pm.le
    rw [first_pow pk.le pm.le, mul_pow]
    exact (mul_le_mul_of_nonneg_right power (pow_nonneg pm.le 3)).trans_eq (by ring)
  · have t := (Real.rpow_le_rpow_of_exponent_le hk (by norm_num :
      (1 / 3 : ℝ) ≤ 3 / 8)).trans hm
    have power := pow_le_pow_left₀ (by positivity) t 3
    rw [← Real.rpow_mul_natCast pk.le] at power
    norm_num at power
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) pm.le
    rw [second_pow pk.le pm.le]
    exact (mul_le_mul_of_nonneg_right power (sq_nonneg m)).trans_eq (by ring)

end Inverse

end SquarePacking.SquareCovering
