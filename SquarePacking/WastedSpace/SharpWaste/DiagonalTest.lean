module

public import SquarePacking.WastedSpace.SharpWaste.Profile
public import SquarePacking.Fourier.TileFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounded mean-zero tests on a physical interval

Use the density of each test directly. The primitive is Lipschitz, but
the density need only be measurable. This allows a test chosen from the
phase of the error of a line profile.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Fourier

/-- In physical units a bounded test on scaled coordinates has the form
\(a(x)=eA'(ex)\). Its integral vanishes over the whole interval. -/
structure DiagonalTest (R e : ℝ) (a : ℝ → ℂ) : Prop where
  measurable : Measurable a
  bound : ∀ x, ‖a x‖ ≤ e
  outside : ∀ x ∉ spanI R, a x = 0
  zero : (∫ x in spanI R, a x) = 0

def testPrimitive (a : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t in Iic x, a t

namespace DiagonalTest

variable {R e : ℝ} {a : ℝ → ℂ}

theorem integrable (h : DiagonalTest R e a) : Integrable a := by
  have eq : (spanI R).indicator a = a := by
    funext x
    by_cases hx : x ∈ spanI R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, h.outside x hx]
  rw [← eq, integrable_indicator_iff (show MeasurableSet (spanI R) from measurableSet_Icc)]
  exact (integrableOn_const (C := e) measure_Icc_lt_top.ne).mono'
    h.measurable.aestronglyMeasurable (ae_of_all _ h.bound)

theorem sub_primitive (h : DiagonalTest R e a) {x y : ℝ} (le : x ≤ y) :
    testPrimitive a y - testPrimitive a x = ∫ t in Icc x y, a t := by
  rw [testPrimitive, testPrimitive, ← setIntegral_sdiff measurableSet_Iic
    h.integrable.integrableOn (Iic_subset_Iic.mpr le), Iic_sdiff_Iic,
    integral_Icc_eq_integral_Ioc]

theorem primitive_left (h : DiagonalTest R e a) {x : ℝ} (hx : x ≤ -R) :
    testPrimitive a x = 0 := by
  have eq : (∫ t in Iic x, a t) = ∫ t in Iio x, a t := setIntegral_congr_set Iio_ae_eq_Iic.symm
  rw [testPrimitive, eq]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
    h.outside t (fun m => (not_lt_of_ge (hx.trans m.1)) ht)

theorem primitive_right (h : DiagonalTest R e a) {x : ℝ} (hx : R ≤ x) :
    testPrimitive a x = 0 := by
  have eq : (∫ t in Iic x, a t) = ∫ t, a t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      h.outside t (fun m => ht (m.2.trans hx))
  rw [testPrimitive, eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero h.outside, h.zero]

theorem primitive_outside (h : DiagonalTest R e a) {x : ℝ} (hx : x ∉ spanI R) :
    testPrimitive a x = 0 := by
  by_cases le : x ≤ -R
  · exact h.primitive_left le
  exact h.primitive_right (le_of_not_ge fun ge => hx ⟨le_of_not_ge le, ge⟩)

theorem primitive_diff (h : DiagonalTest R e a) (x y : ℝ) :
    ‖testPrimitive a x - testPrimitive a y‖ ≤ e * |x - y| := by
  have ordered (u v : ℝ) (le : v ≤ u) :
      ‖testPrimitive a u - testPrimitive a v‖ ≤ e * |u - v| := by
    rw [h.sub_primitive le, abs_of_nonneg (sub_nonneg.mpr le)]
    exact (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
      (fun t _ => h.bound t)).trans_eq (by rw [Real.volume_real_Icc, max_eq_left
        (sub_nonneg.mpr le)])
  rcases le_total y x with le | le
  · exact ordered x y le
  · rw [norm_sub_rev, abs_sub_comm]
    exact ordered y x le

theorem continuous_primitive (h : DiagonalTest R e a) : Continuous (testPrimitive a) := by
  have he := (norm_nonneg _).trans (h.bound 0)
  have lip : LipschitzWith (Real.toNNReal e) (testPrimitive a) := by
    rw [lipschitzWith_iff_norm_sub_le]
    simpa only [Real.norm_eq_abs, Real.coe_toNNReal e he] using h.primitive_diff
  exact lip.continuous

theorem norm_primitive (h : DiagonalTest R e a) (hr : 0 ≤ R) (x : ℝ) :
    ‖testPrimitive a x‖ ≤ 2 * R * e := by
  have he := (norm_nonneg _).trans (h.bound 0)
  by_cases hx : x ∈ spanI R
  · have hi := h.primitive_diff x (-R)
    rw [h.primitive_left le_rfl, sub_zero, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hi
    exact hi.trans (by nlinarith [mul_le_mul_of_nonneg_left hx.2 he])
  rw [h.primitive_outside hx, norm_zero]
  positivity

end DiagonalTest

end SquarePacking.WastedSpace.SharpWaste
