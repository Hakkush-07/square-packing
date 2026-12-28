module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the angle before contraction

The turned angle is prescribed, so the formula for the turn is implicit.
Surjectivity suffices. Neither differentiability of the ramp at its corners
nor a monotone dependence of the turned angle on the input is required.
-/

@[expose] public section
noncomputable section

open Real Set

namespace SquarePacking.Finite.Interpolation

/-- Tangent of the turn when the larger ramp height at the center is H. -/
def turnTangent (t H θ : ℝ) :=
  t * sin θ * (cos θ - sin θ) * H / (1 - t * (cos θ - sin θ) * cos θ * H)

theorem angle_exists {t H φ : ℝ} (ht : t ∈ Icc 0 (0.04 : ℝ)) (hh : H ∈ Icc (0 : ℝ) 1)
    (hφ : φ ∈ Icc 0 (π / 4)) :
    ∃ θ ∈ Icc 0 (π / 4), θ + arctan (turnTangent t H θ) = φ := by
  have hd (θ : ℝ) : 0 < 1 - t * (cos θ - sin θ) * cos θ * H := by
    have ha : (cos θ - sin θ) * cos θ ≤ 2 := by
      nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (sin θ + cos θ), sq_nonneg (sin θ)]
    have h₁ := mul_le_mul_of_nonneg_right ha hh.1
    have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (show 2 * H ≤ 2 by linarith [hh.2])) ht.1
    linarith [ht.2]
  let f (θ : ℝ) := θ + arctan (turnTangent t H θ)
  have hc : Continuous f := by
    unfold f turnTangent
    fun_prop (disch := intro x; exact (hd x).ne')
  have h₀ : f 0 = 0 := by simp [f, turnTangent]
  have h₁ : f (π / 4) = π / 4 := by
    simp [f, turnTangent, sin_pi_div_four, cos_pi_div_four]
  exact intermediate_value_Icc (by positivity : (0 : ℝ) ≤ π / 4)
    hc.continuousOn (show φ ∈ Icc (f 0) (f (π / 4)) by rwa [h₀, h₁])

end SquarePacking.Finite.Interpolation
