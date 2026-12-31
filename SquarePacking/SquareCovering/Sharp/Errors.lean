module

public import SquarePacking.SquareCovering.Sharp.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform and relative errors in the optimal construction -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Sharp

open Construction Profile

variable {L δ u R : ℝ}

theorem additive (hl : 1 ≤ L) (hd : 0 < δ) (d : δ ≤ 1)
    (gap : 1 ≤ L * δ ^ 2) (eq : L = 96 * δ * u ^ 20) :
    δ * u ^ 11 + u ^ 6 ≤ 2 * L ^ (11 / 20 : ℝ) := by
  have hp := zero_lt_one.trans_le hl
  have b : (L ^ (11 / 20 : ℝ)) ^ 20 = L ^ 11 := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have first : δ * u ^ 11 ≤ L ^ (11 / 20 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity)
    rw [b, eq]
    have y : δ ^ 9 ≤ 1 := pow_le_one₀ hd.le d
    linarith only [mul_le_mul_of_nonneg_right y
      (show 0 ≤ δ ^ 11 * u ^ 220 by positivity), show 0 ≤ δ ^ 11 * u ^ 220 by positivity]
  have second : u ^ 6 ≤ L ^ (11 / 20 : ℝ) := by
    have y : u ^ 40 ≤ L ^ 3 := by
      have idn : L ^ 3 = 96 ^ 2 * (L * δ ^ 2) * u ^ 40 := by rw [eq]; ring
      linarith only [idn,mul_le_mul_of_nonneg_right gap (show 0 ≤ u ^ 40 by positivity),
        show 0 ≤ u ^ 40 by positivity]
    apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity)
    rw [b]
    linarith only [pow_le_pow_left₀ (by positivity) y 3,
      show L ^ 9 ≤ L ^ 11 from pow_le_pow_right₀ hl (by decide)]
  linarith only [first,second]

theorem transition (hl : 1 ≤ L)
    (far : 1 ≤ δ * L ^ (3 / 7 : ℝ)) : 1 ≤ L * δ ^ 2 := by
  have hp := zero_lt_one.trans_le hl
  have up : (L ^ (3 / 7 : ℝ)) ^ 2 ≤ L := by
    rw [← Real.rpow_mul_natCast hp.le]
    exact (Real.rpow_le_rpow_of_exponent_le hl (by norm_num :
      (3 / 7 : ℝ) * ↑(2 : ℕ) ≤ 1)).trans_eq (Real.rpow_one _)
  have x := one_le_pow₀ (n := 2) far
  rw [mul_pow] at x
  linarith only [x,mul_le_mul_of_nonneg_left up (sq_nonneg δ)]

/-- The two errors divided by the main scale are `1/u` and `1/(δ u⁶)`.
The tenth power of `δ u⁶` is `(δ L^(3/7))⁷ / 96³`. -/
theorem relative (hl : 0 < L) (hd : 0 < δ) (d : δ ≤ 1)
    (hu : 0 < u) (eq : L = 96 * δ * u ^ 20)
    (large : 96 * R ^ 20 ≤ L) (far : 96 ^ 3 * R ^ 10 ≤ (δ * L ^ (3 / 7 : ℝ)) ^ 7) :
    R * (δ * u ^ 11 + u ^ 6) ≤ 2 * δ * u ^ 12 := by
  have h : R ≤ u := by
    apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) hu.le
    linarith only [large,eq,mul_le_mul_of_nonneg_right d (pow_nonneg hu.le 20)]
  have k : R ≤ δ * u ^ 6 := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
    have t : (L ^ (3 / 7 : ℝ)) ^ 7 = L ^ 3 := by
      rw [← Real.rpow_mul_natCast hl.le]
      norm_num
    rw [mul_pow,t,eq] at far
    linarith only [far]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ δ * u ^ 11 by positivity),
    mul_le_mul_of_nonneg_right k (pow_nonneg hu.le 6)]

end SquarePacking.SquareCovering.Sharp
