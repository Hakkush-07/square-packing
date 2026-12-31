module

public import SquarePacking.SquareCovering.Profile.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The area cancellation and the cost of moving the cut -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction


/-- Area below the line of slope `q + ω` which bends to slope `q`
after `a`. We use this polynomial on a nominal width `N`. -/
def wedge (N q ω a : ℝ) := q * N ^ 2 / 2 + ω * (a * N - a ^ 2 / 2)

/-- Remaining area above a straight cut, using the nominal width in
its triangular correction. -/
def balance (W T q N z : ℝ) := W * T + z * T ^ 2 / 2 - q * N ^ 2 / 2

namespace Block

variable (s : Block)

/-- Completing the square makes the same cancellation work at every
stopping height. The parameters need not be chosen asymptotically. -/
theorem rebate :
    s.ω * (s.r * s.M * s.N - (s.r * s.M) ^ 2 / 2) =
      (s.g - 1) * s.M * s.N - s.z * s.g ^ 2 * (s.M : ℝ) ^ 2 / 2 := by
  have a := congrArg (· * (s.M : ℝ) * s.N) s.rise
  have b := congrArg (· * s.r * (s.M : ℝ) ^ 2) s.rise
  have c := congrArg (· * (s.M : ℝ) ^ 2) s.drift
  linarith only [a, b, c]

theorem full_rebate :
    (s.g - 1) * s.M * s.N - s.z * s.g ^ 2 * (s.M : ℝ) ^ 2 / 2 ≤
      s.ω * (s.N : ℝ) ^ 2 / 2 := by
  rw [← s.rebate]
  linarith only [mul_nonneg s.hw (sq_nonneg (s.N - s.r * s.M : ℝ))]

/-- The area charged to a block includes the gain above its nominal
height. The final two terms are the tolerances at the side and top. -/
theorem charge {F t : ℝ} (ht : 0 ≤ t)
    (width : (s.N : ℝ) ≤ s.W + (s.g - 1) * s.N + 1500 * t)
    (wm : s.W ≤ s.N) (zM : s.z * s.M ≤ 4) (small : s.q ^ 2 ≤ t)
    (low : (s.M : ℝ) - 10 * t ≤ F) (high : F ≤ s.M) :
    s.M * (s.N : ℝ) ≤ s.W * F + s.z * F ^ 2 / 2 +
      ((s.g - 1) * s.M * s.N - s.z * s.g ^ 2 * (s.M : ℝ) ^ 2 / 2) +
      1510 * t * s.M + 50 * t * s.N := by
  have a := mul_le_mul_of_nonneg_right width (Nat.cast_nonneg s.M)
  have b := mul_le_mul_of_nonneg_left (sub_nonneg.mpr high) (sub_nonneg.mpr wm)
  have c := mul_le_mul_of_nonneg_left (sub_nonneg.mpr low) (Nat.cast_nonneg s.N)
  have d := mul_le_mul_of_nonneg_left (sub_nonneg.mpr high) (sub_nonneg.mpr zM)
  have e := mul_nonneg s.hz (sq_nonneg (s.M - F : ℝ))
  have f := mul_le_mul zM small (sq_nonneg _) (by norm_num)
  have v := congrArg (s.z * · * (s.M : ℝ) ^ 2) s.sq
  have n : (1 : ℝ) ≤ s.N := by exact_mod_cast s.hn
  linarith only [a, b, c, d, e, v, low, mul_le_mul_of_nonneg_right f (Nat.cast_nonneg s.M),
    mul_le_mul_of_nonneg_left n ht, mul_nonneg ht (Nat.cast_nonneg s.M), ht]

/-- On a full step, retiring `b` columns shortens the upper cut.
Its slope contribution telescopes against the next triangular correction. -/
theorem retired {T F b N' p : ℝ} (hp : 0 ≤ p) (b0 : 0 ≤ b) (bn : b ≤ s.N)
    (reset : N' + b = s.N + 1) (near : s.N - 4 ≤ s.W + s.z * F) :
    balance (s.W + s.z * (F + p * b) - b) (T - (F + p * b)) p N' s.z +
      (b * (T - F) - p * b ^ 2 / 2) + s.W * F + s.z * F ^ 2 / 2 +
      (p - s.q) * (s.N : ℝ) ^ 2 / 2 ≤ balance s.W T s.q s.N s.z + 4 * p * s.N := by
  rw [show N' = s.N + 1 - b by linarith only [reset]]
  unfold balance
  linarith only [mul_le_mul_of_nonneg_left near (mul_nonneg hp b0),
    mul_le_mul_of_nonneg_left bn hp, mul_nonneg s.hz (sq_nonneg (p * b)), hp]

end Block

/-- The exact area between two straight cuts. This identity retains
the sloping-wall denominator needed when comparing leading coefficients. -/
theorem straight_area {W T F q p z : ℝ} (h : 0 < 1 - z * q) (h' : 0 < 1 - z * p) :
    (W * T + z * T ^ 2 / 2 - q * W ^ 2 / (2 * (1 - z * q))) -
    ((W + z * F) * (T - F) + z * (T - F) ^ 2 / 2 -
      p * (W + z * F) ^ 2 / (2 * (1 - z * p))) =
    (W * F + z * F ^ 2 / 2) / (1 - z * q) +
      (p - q) * (W + z * F) ^ 2 / (2 * (1 - z * q) * (1 - z * p)) := by
  field_simp
  ring

end SquarePacking.SquareCovering.Profile
