module

public import SquarePacking.WastedSpace.Transition.LineScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clearance on the scale of long contacts -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Filter

/-- The proof uses x = y⁸ and k = y¹²⁰. This keeps the two
asymptotic inequalities polynomial. -/
private theorem clearance_power {M σ y r : ℝ} (hy : 2 ≤ y)
    (big : 106 ^ 2 * M ≤ σ * y) (hr : 0 ≤ r) (bound : y ^ 120 * r ≤ M * y ^ 72) :
    2 * (1 / (y ^ 8) ^ 5) ≤ 1 / y ^ 29 ∧
    r * (100 * y ^ 9 + 6) ^ 2 ≤ σ * (1 / y ^ 29) := by
  have h : 1 ≤ y := by linarith
  have p : 0 < y := by linarith
  constructor
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul]
    have b := mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ y ^ 29)
    linarith only [b, pow_le_pow_right₀ h (by decide : 30 ≤ 8 * 5)]
  have s : 100 * y ^ 9 + 6 ≤ 106 * y ^ 9 := by linarith [one_le_pow₀ h (n := 9)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) s 2) hr).trans
  rw [mul_one_div, le_div_iff₀ (by positivity : 0 < y ^ 29)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < y ^ 73)
  have b := mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ y ^ 72)
  linarith only [bound,b]

/-- With the slit cutoff k^(-1/3), clearance excludes every inclination
at least k^(-29/120) in a box of radius 100 k^(3/40). -/
theorem clearance_scale {M σ : ℝ} (ps : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ {r : ℝ}, 0 ≤ r → k * r ≤ M * (k : ℝ) ^ (3 / 5 : ℝ) →
    let x := (k : ℝ) ^ (1 / 15 : ℝ)
    let μ := 1 / (k : ℝ) ^ (29 / 120 : ℝ)
    let R := 100 * (k : ℝ) ^ (3 / 40 : ℝ)
    2 * (1 / x ^ 5) ≤ μ ∧ r * (R + 6) ^ 2 ≤ σ * μ := by
  have growth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 120)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [growth.eventually (eventually_ge_atTop 2),
    growth.eventually (eventually_ge_atTop (106 ^ 2 * M / σ))] with k hk hb
  intro r hr size
  let y := (k : ℝ) ^ (1 / 120 : ℝ)
  have h (n : ℕ) : y ^ n = (k : ℝ) ^ ((1 / 120 : ℝ) * n) :=
    (Real.rpow_mul_natCast (by positivity) _ _).symm
  have b : y ^ 120 * r ≤ M * y ^ 72 := by
    rw [h,h]; norm_num; exact size
  have a := clearance_power (show 2 ≤ y from hk) ((div_le_iff₀' ps).mp hb) hr b
  rw [h 8,h 29,h 9] at a
  norm_num at a
  simpa only [one_div] using a

end SquarePacking.WastedSpace.Transition
