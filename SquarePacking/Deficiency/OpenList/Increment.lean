module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sharp cost of a gap between levels

For final capped height U and gap d, apply the bound on r³(1 − r²)
at r = (U²d)^(1/6). This bounds U d by the jump cost plus U^(5/3) d^(4/3).
The two-term inequality pays for the preceding plateau and leaves a
telescoping difference of fourth powers of cube roots.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.OpenList

/-- The sharp constant for a path starting at zero with one free endpoint. -/
def coefficient : ℝ := 2 / 5 * (3 / 5) * Real.sqrt (3 / 5)

theorem coefficient_pos : 0 < coefficient := by unfold coefficient; positivity

theorem coefficient_sq : coefficient ^ 2 = 108 / 3125 := by
  rw [coefficient, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Maximize r³(1 − r²) for r ≥ 0 by factoring at r = √(3/5). -/
theorem scalar_max {r : ℝ} (hr : 0 ≤ r) : r ^ 3 * (1 - r ^ 2) ≤ coefficient := by
  let s := Real.sqrt (3 / 5)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have he : s ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have fact : 0 ≤ (r - s) ^ 2 * (3 * r ^ 3 + 6 * r ^ 2 * s + 4 * r * s ^ 2 + 2 * s ^ 3) :=
    by positivity
  change _ ≤ 2 / 5 * (3 / 5) * s
  have hs5 : s ^ 5 = (3 / 5) ^ 2 * s := by
    rw [show s ^ 5 = (s ^ 2) ^ 2 * s by ring, he]
  linarith only [fact, hs5, congrArg (· * r ^ 3) he]

def root (x : ℝ) := x ^ (1 / 3 : ℝ)

private theorem root_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ root x :=
  Real.rpow_nonneg hx _

private theorem root_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : root x ≤ root y :=
  Real.rpow_le_rpow hx h (by norm_num)

private theorem cube {x : ℝ} (hx : 0 ≤ x) : root x ^ 3 = x := by
  rw [root, ← Real.rpow_mul_natCast hx]
  norm_num

/-- The level raised to the power 4/3, for nonnegative levels. -/
def mass (x : ℝ) := x * root x

/-- The complementary power 5/3, so the product with mass is cubic. -/
def weight (x : ℝ) := x * root x ^ 2

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

theorem weight_mass {x : ℝ} (hx : 0 ≤ x) : weight x * mass x = x ^ 3 := by
  rw [weight, mass, show x * root x ^ 2 * (x * root x) = x ^ 2 * root x ^ 3 by ring, cube hx]
  ring

private theorem weighted {U d : ℝ} (hu : 0 ≤ U) (hd : 0 ≤ d) :
    U * d ≤ coefficient * Real.sqrt d + weight U * mass d := by
  let w := root U ^ 2 * root d
  have hw : 0 ≤ w := mul_nonneg (sq_nonneg (root U)) (root_nn hd)
  have eq : Real.sqrt w ^ 3 = U * Real.sqrt d := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hw, mul_pow U, Real.sq_sqrt hd]
    unfold w
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, cube hu, cube hd]
  have h := scalar_max (Real.sqrt_nonneg w)
  rw [eq, Real.sq_sqrt hw] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg d)
  change U * Real.sqrt d * (1 - w) * Real.sqrt d ≤ _ at h'
  rw [show U * Real.sqrt d * (1 - w) * Real.sqrt d =
    U * (Real.sqrt d ^ 2) * (1 - w) by ring, Real.sq_sqrt hd] at h'
  unfold w at h'
  unfold weight mass
  linarith only [h']

private theorem root_step {x u : ℝ} (hx : 0 ≤ x) (h : x ≤ u) :
    u - x ≤ 3 * root u ^ 2 * (root u - root x) := by
  have hs := root_nn (hx.trans h)
  have ht := root_nn hx
  have factor : 0 ≤ (root u - root x) ^ 2 * (2 * root u + root x) := by positivity
  linarith only [factor, cube hx, cube (hx.trans h)]

/-- Homogeneous version of x^(4/3) + y^(4/3) + x²y ≤ 1 for x + y = 1.
Keeping the scale avoids division at zero. -/
theorem two_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 2 * y ≤ weight (x + y) * (mass (x + y) - mass x - mass y) := by
  let u := x + y
  have hu : 0 ≤ u := add_nonneg hx hy
  have h₁ : y ≤ 3 * root u ^ 2 * (root u - root x) := by
    simpa only [add_sub_cancel_left] using root_step hx (le_add_of_nonneg_right hy)
  have h₂ : x ≤ 3 * root u ^ 2 * (root u - root y) := by
    simpa only [add_sub_cancel_right] using root_step hy (le_add_of_nonneg_left hx)
  have sq := mul_nonneg (sq_nonneg (root u - 2 * root y))
    (add_nonneg (root_nn hu) (root_nn hy))
  have h₃ : 3 * x ≤ u + y + 3 * root u ^ 2 * (root u - root y) := by
    have e : u = x + y := rfl
    linarith only [sq, cube hu, cube hy, e]
  change _ ≤ weight u * (mass u - mass x - mass y)
  rw [weight, mass, mass, mass, show u * root u = x * root u + y * root u by
    rw [← add_mul]]
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hu hx),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg y), mul_le_mul_of_nonneg_left h₃ (mul_nonneg hx hy)]

/-- A gap of length d follows a plateau of height x, with x + d ≤ U. -/
theorem increment {x d U : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hs : x + d ≤ U) :
    x ^ 2 * d + U * d ≤ coefficient * Real.sqrt d + weight U * (mass (x + d) - mass x) := by
  have h := add_nonneg hx hd
  have hw : weight (x + d) ≤ weight U :=
    mul_le_mul hs (pow_le_pow_left₀ (root_nn h) (root_mono h hs) 2)
      (sq_nonneg _) (h.trans hs)
  have nm : 0 ≤ mass (x + d) - mass x - mass d := by
    rw [mass, mass, mass, add_mul]
    linarith only [mul_le_mul_of_nonneg_left (root_mono hx (le_add_of_nonneg_right hd)) hx,
      mul_le_mul_of_nonneg_left (root_mono hd (le_add_of_nonneg_left hx)) hd]
  linarith only [weighted (h.trans hs) hd,
    (two_term hx hd).trans (mul_le_mul_of_nonneg_right hw nm)]

end SquarePacking.Deficiency.OpenList
