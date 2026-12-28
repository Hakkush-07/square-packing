module

public import SquarePacking.WastedSpace.SharpWaste.DiagonalBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Testing the distance from a constant

Subtract the mean from a bounded complex sign and divide by two.
The result is an admissible mean-zero test whose pairing with the
profile is exactly half the integral of the absolute deviation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def spanMean (R : ℝ) (f : ℝ → ℂ) : ℂ := (2 * R)⁻¹ • ∫ x in spanI R, f x

variable {R : ℝ} {f : ℝ → ℂ}

theorem integrableOn_unit_span (R : ℝ) (mf : Measurable f) (hf : ∀ x, ‖f x‖ ≤ 1) :
    IntegrableOn f (spanI R) :=
  (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
    mf.aestronglyMeasurable (ae_of_all _ hf)

theorem norm_spanMean_le (hr : 0 < R) (hf : ∀ x, ‖f x‖ ≤ 1) : ‖spanMean R f‖ ≤ 1 := by
  have h := norm_setIntegral_le_of_norm_le_const (s := spanI R) (μ := volume) (f := f)
    measure_Icc_lt_top (fun x _ => hf x)
  rw [length_spanI hr.le, one_mul] at h
  rw [spanMean, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

theorem integral_sub_spanMean (hr : 0 < R) (hi : IntegrableOn f (spanI R)) :
    (∫ x in spanI R, f x - spanMean R f) = 0 := by
  rw [integral_sub hi (integrableOn_const measure_Icc_lt_top.ne), setIntegral_const,
    length_spanI hr.le, spanMean, smul_inv_smul₀ (by positivity), sub_self]

private def centeredTest (R : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  (spanI R).indicator fun x => (f x - spanMean R f) / 2

private theorem centeredTest_admissible (hr : 0 < R) (mf : Measurable f)
    (hf : ∀ x, ‖f x‖ ≤ 1) : DiagonalTest R 1 (centeredTest R f) := by
  have ms : MeasurableSet (spanI R) := measurableSet_Icc
  refine ⟨((mf.sub measurable_const).div_const _).indicator ms, ?_,
    fun _ hx => indicator_of_notMem hx _, ?_⟩
  · intro x
    by_cases h : x ∈ spanI R
    · rw [centeredTest, indicator_of_mem h, norm_div]
      norm_num
      linarith [norm_sub_le (f x) (spanMean R f), hf x, norm_spanMean_le hr hf]
    · rw [centeredTest, indicator_of_notMem h, norm_zero]
      exact zero_le_one
  · rw [centeredTest, setIntegral_indicator ms, inter_self, integral_div,
      integral_sub_spanMean hr (integrableOn_unit_span R mf hf), zero_div]

private def dualSign (z : ℂ) : ℂ := (‖z‖ : ℂ) / z

private theorem dualSign_le (z : ℂ) : ‖dualSign z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [dualSign, hz]
  rw [dualSign, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

private theorem dualSign_mul (z : ℂ) : dualSign z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  exact div_mul_cancel₀ _ hz

/-- A single test detects the full L¹ deviation, even for a complex profile. -/
theorem exists_deviation_test (hr : 0 < R) (mf : Measurable f) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ a, DiagonalTest R 1 a ∧
      (∫ x in spanI R, ‖f x - spanMean R f‖) = 2 * ‖∫ x in spanI R, a x * f x‖ := by
  let c := spanMean R f
  let g := fun x => dualSign (f x - c)
  let a := centeredTest R g
  have mg : Measurable g := (Complex.measurable_ofReal.comp
    (mf.sub measurable_const).norm).div (mf.sub measurable_const)
  have ha : DiagonalTest R 1 a := centeredTest_admissible hr mg (fun _ => dualSign_le _)
  refine ⟨a, ha, ?_⟩
  have ia := ha.mul_integrable mf hf
  have ib : IntegrableOn (fun x => a x * c) (spanI R) := ha.integrable.integrableOn.mul_const c
  have hi := integrableOn_unit_span R mf hf
  have ic : IntegrableOn (fun x => f x - c) (spanI R) :=
    hi.sub (integrableOn_const measure_Icc_lt_top.ne)
  have id : IntegrableOn (fun x => (‖f x - c‖ : ℂ)) (spanI R) := ic.norm.ofReal
  have k : IntegrableOn (fun x => spanMean R g * (f x - c)) (spanI R) :=
    ic.const_mul (spanMean R g)
  have eq : (∫ x in spanI R, a x * f x) = (↑(∫ x in spanI R, ‖f x - c‖) : ℂ) / 2 := by
    have step : (∫ x in spanI R, a x * f x - a x * c) =
        ∫ x in spanI R, ((‖f x - c‖ : ℂ) - spanMean R g * (f x - c)) / 2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      dsimp only [a, centeredTest]
      change x ∈ spanI R at hx
      rw [indicator_of_mem hx, ← dualSign_mul (f x - c)]
      change (g x - _) / 2 * _ - (g x - _) / 2 * _ = (g x * _ - _) / 2
      ring
    rw [integral_sub ia ib, integral_mul_const, ha.zero, zero_mul, sub_zero,
      integral_div, integral_sub id k, integral_const_mul, integral_sub_spanMean hr hi,
      mul_zero, sub_zero, integral_complex_ofReal] at step
    exact step
  rw [eq, norm_div, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg fun _ => norm_nonneg _)]
  norm_num
  unfold c
  ring

end SquarePacking.WastedSpace.SharpWaste
