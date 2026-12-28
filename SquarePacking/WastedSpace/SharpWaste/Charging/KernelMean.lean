module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Quadrature
public import SquarePacking.WastedSpace.SharpWaste.TranslatedStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving a section through the smoothing kernel

A uniform bound for each translate in the support passes to the normalized
convolution with no change to the error.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {w : ℝ → ℝ} {D M : ℝ}

theorem kernel_mass : (∫ z, angleKernel z) = 1 := by
  have m := integral_angleKernel_sub 0
  rw [Measure.volume_eq_prod, integral_sub_left_eq_self] at m
  rwa [Measure.volume_eq_prod]

theorem kernel_int : Integrable angleKernel :=
  contDiff_angleKernel.continuous.integrable_of_hasCompactSupport compact_angleKernel

theorem kernel_mean (hw : SectionWeight w D M)
    {P : ℝ → Point} (cp : Continuous P) {f : Point → ℝ} (mf : Measurable f)
    {A V E : ℝ} (bd : ∀ z, |f z| ≤ A)
    (raw : ∀ z, angleKernel z ≠ 0 →
      |(∫ x in Icc 0 D, w x * f (P x - z)) - V| ≤ E) :
    |(∫ x in Icc 0 D, w x * (∫ z, angleKernel z * f (P x - z))) - V| ≤ E := by
  let F (x : ℝ) (z : Point) := w x * angleKernel z * f (P x - z)
  have iF : Integrable (Function.uncurry F) ((volume.restrict (Icc 0 D)).prod volume) :=
    ((hw.cont.integrableOn_Icc (μ := volume)).mul_prod kernel_int).mul_bdd
      (mf.comp ((cp.measurable.comp measurable_fst).sub measurable_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => bd (P p.1 - p.2))
  have eq : (∫ x in Icc 0 D, w x * (∫ z, angleKernel z * f (P x - z))) =
      ∫ z, ∫ x in Icc 0 D, F x z := by
    rw [← integral_integral_swap iF]
    simp only [F, mul_assoc, integral_const_mul]
  have i : Integrable (fun z => ∫ x in Icc 0 D, F x z) := iF.integral_prod_right
  rw [eq, ← one_mul V, ← kernel_mass, ← integral_mul_const,
    ← integral_sub i (kernel_int.mul_const V)]
  apply abs_integral_le_integral_abs.trans
  apply le_trans (b := ∫ z, angleKernel z * E)
  · apply integral_mono (i.sub (kernel_int.mul_const V)).abs
      (kernel_int.mul_const E)
    intro z
    have e : (∫ x in Icc 0 D, F x z) = angleKernel z * ∫ x in Icc 0 D, w x * f (P x - z) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by unfold F; ring)
    change |(∫ x in Icc 0 D, F x z) - angleKernel z * V| ≤ _
    rw [e, ← mul_sub, abs_mul, abs_of_nonneg (angleKernel_nonneg _)]
    by_cases zero : angleKernel z = 0
    · simp [zero]
    exact mul_le_mul_of_nonneg_left (raw z zero) (angleKernel_nonneg _)
  rw [integral_mul_const, kernel_mass, one_mul]

def rawAngle {ι : Type*} (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection) (p : Point) :=
  -d.sign * tileField tile (signedCap δ ∘ tile) p

def sectionAngle {ι : Type*} (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection) (p : Point) :=
  -d.sign * signedField tile δ (d.physical p)

theorem sectionAngle_eq {ι : Type*} (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection)
    (p : Point) : sectionAngle tile δ d p =
      ∫ z, angleKernel z * rawAngle tile δ d (d.physical p - z) := by
  unfold sectionAngle signedField convolution
  rw [Measure.volume_eq_prod,
    ← integral_sub_left_eq_self _ ((volume : Measure ℝ).prod volume) (d.physical p),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [sub_sub_cancel, ContinuousLinearMap.mul_apply', rawAngle]
  ring

end SquarePacking.WastedSpace.SharpWaste.Charging
