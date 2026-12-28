module

public import SquarePacking.WastedSpace.SharpWaste.ProfileProduct
public import SquarePacking.WastedSpace.SharpWaste.ScaledProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scaling mean-zero densities

The factor e in the density cancels the length change in a profile
pairing. Both factors are important when applying the physical bound.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {e R : ℝ} {a : ℝ → ℂ}

def testDensity (a : ℝ → ℂ) (e x : ℝ) : ℂ := (e : ℂ) * a (e * x)

theorem integral_testDensity (he : 0 < e) (hr : 0 ≤ R) (a : ℝ → ℂ) :
    (∫ x in spanI (R / e), testDensity a e x) = ∫ x in spanI R, a x := by
  have h := integral_span_div (fun t => a (e * t)) he hr
  simp only [mul_div_cancel₀ _ he.ne', Complex.real_smul] at h
  unfold testDensity
  rw [integral_const_mul, ← h]

theorem DiagonalTest.scale (h : DiagonalTest R 1 a) (he : 0 < e) (hr : 0 ≤ R) :
    DiagonalTest (R / e) e (testDensity a e) := by
  refine ⟨measurable_const.mul (h.measurable.comp (measurable_const.mul measurable_id')), ?_, ?_,
    (integral_testDensity he hr a).trans h.zero⟩
  · intro x
    rw [testDensity, norm_mul, Complex.norm_real, Real.norm_of_nonneg he.le]
    exact mul_le_of_le_one_right he.le (h.bound _)
  · intro x hx
    have out : e * x ∉ spanI R := by
      intro h'
      exact hx ⟨by rw [← neg_div, div_le_iff₀' he]; exact h'.1, (le_div_iff₀' he).mpr h'.2⟩
    rw [testDensity, h.outside _ out, mul_zero]

theorem profileTest_scaled (he : 0 < e) (hr : 0 ≤ R) (a : ℝ → ℂ) (F : Point → ℂ) :
    profileTest a (scaledPhase F e) R = profileTest (testDensity a e) F (R / e) := by
  unfold profileTest
  rw [← integral_testDensity he hr]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  simp only [testDensity, lineProfile_scaled F he hr, mul_div_cancel_left₀ _ he.ne', mul_assoc]

end SquarePacking.WastedSpace.SharpWaste
