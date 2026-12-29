module

public import SquarePacking.Deficiency.PhysicalWindows.Projection
public import SquarePacking.WastedSpace.SharpWaste.SlopeFit
public import SquarePacking.Transport.PhaseIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Response of the short slope to an affine phase

The projection removes the intercept. Differentiating the product of
the weight and the phase gives the exact response, including the loss
from averaging across the section. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope PhysicalWindows

open scoped ComplexConjugate

variable {w : ℝ → ℝ} {D m L N s : ℝ} {c : ℂ}

theorem phase_trace (hc : ‖c‖ = 1) (s : ℝ) : Trace (sectionPhase c s) :=
  ⟨(continuous_sectionPhase c s).measurable,
    fun x => ((norm_sectionPhase c s x).trans hc).le⟩

/-- Integration by parts with a padded kernel, in the same sign convention
as the derivative average in the physical short slope. -/
theorem phase_derivative (W : Kernel w D m L N) (hd : 0 ≤ D) (hc : ‖c‖ = 1) (s : ℝ) :
    average (fun x => -deriv w x) m (sectionPhase c s) =
      average w m (sectionPhase c s) * (↑(2 * Real.pi * s) * Complex.I) := by
  let Z := sectionPhase c s
  let q := (↑(2 * Real.pi * s) * Complex.I)
  let X := fun x => (w x : ℂ) * Z x
  let Y := fun x => ↑(deriv w x) * Z x
  have T : Trace Z := phase_trace hc s
  have ix : Integrable X := T.integrable W.int
  have iy : Integrable Y := T.integrable W.int_deriv
  have step (x : ℝ) : HasDerivAt X (Y x + X x * q) x := by
    have line : HasDerivAt (fun y : ℝ => y * s) s x := by
      simpa using (hasDerivAt_id' x).mul_const s
    have p : HasDerivAt Z (Z x * q) x := by
      change HasDerivAt _ (c * gridPhase (x * s) * q) x
      rw [mul_assoc]
      exact (hasDerivAt_gridPhase line).const_mul c
    change HasDerivAt _ (Y x + (w x : ℂ) * Z x * q) x
    rw [mul_assoc]
    exact (W.regular.differentiable_one x).hasDerivAt.ofReal_comp.mul p
  have vanish (x) (hx : x ∉ Icc 0 D) : Y x + X x * q = 0 := by
    have h : x ∉ Icc 10 (D - 10) := fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [X, Y, W.zero x h, W.zero_deriv x h]
  have zero : (∫ x, Y x) + (∫ x, X x) * q = 0 := by
    rw [← integral_mul_const, ← integral_add iy (ix.mul_const q),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero vanish, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hd,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => step x)
        ((iy.add (ix.mul_const q)).intervalIntegrable ..)]
    simp [X, W.zero D (fun h => by linarith [h.2]), W.zero 0 (fun h => by linarith [h.1])]
  have eq : moment (fun x => -deriv w x) Z = moment w Z * q := by
    simp only [moment, Complex.ofReal_neg, neg_mul, integral_neg]
    exact (neg_eq_of_add_eq_zero_right zero)
  change moment _ Z / (m : ℂ) = moment w Z / (m : ℂ) * q
  rw [eq, div_mul_eq_mul_div]

theorem phase_slope (W : Kernel w D m L N) (hd : 0 ≤ D) (hc : ‖c‖ = 1) (s : ℝ) :
    slope w m (sectionPhase c s) = s * ‖average w m (sectionPhase c s)‖ ^ 2 := by
  rw [ShortSlope.slope, phase_derivative W hd hc, project, ← mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_im, Complex.ofReal_re]
  field_simp

theorem phase_mean_error (W : Padded w D m L) (hc : ‖c‖ = 1) (s : ℝ) :
    ‖average w m (sectionPhase c s) - c‖ ≤ 2 * Real.pi * D * |s| := by
  apply ((phase_trace hc s).mean_error W c).trans
  rw [div_le_iff₀ W.pos, mul_comm _ m, ← W.mass, ← integral_mul_const]
  have supp (x : ℝ) (hx : x ∉ Icc 0 D) : w x * ‖sectionPhase c s x - c‖ = 0 := by
    rw [W.support x hx, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero supp]
  apply setIntegral_mono_on
    (W.cont.mul ((continuous_sectionPhase c s).sub continuous_const).norm).integrableOn_Icc
    (W.cont.mul continuous_const).integrableOn_Icc measurableSet_Icc
  intro x hx
  change w x * ‖sectionPhase c s x - c‖ ≤ w x * (2 * Real.pi * D * |s|)
  apply mul_le_mul_of_nonneg_left _ (W.range x).1
  rw [sectionPhase, ← mul_sub_one, norm_mul, hc, one_mul, ← gridPhase_zero]
  apply (norm_gridPhase_sub_le ..).trans
  rw [sub_zero, abs_mul, abs_of_nonneg hx.1, ← mul_assoc]
  gcongr
  exact hx.2

theorem phase_loss (W : Kernel w D m L N) (hd : 0 ≤ D) (hc : ‖c‖ = 1) (s : ℝ) :
    |slope w m (sectionPhase c s) - s| ≤ 4 * Real.pi * D * |s| ^ 2 := by
  let A := average w m (sectionPhase c s)
  have bound : ‖A‖ ≤ 1 := (phase_trace hc s).norm_mean W.toPadded
  have low : 1 - ‖A‖ ≤ 2 * Real.pi * D * |s| := by
    have h := norm_sub_norm_le c A
    rw [hc, norm_sub_rev] at h
    exact h.trans (phase_mean_error W.toPadded hc s)
  have gap : |‖A‖ ^ 2 - 1| ≤ 2 * (2 * Real.pi * D * |s|) := by
    rw [abs_of_nonpos (by nlinarith [norm_nonneg A])]
    nlinarith [sq_nonneg (1 - ‖A‖)]
  rw [phase_slope W hd hc, ← mul_sub_one, abs_mul]
  exact (mul_le_mul_of_nonneg_left gap (abs_nonneg s)).trans_eq (by ring)

end SquarePacking.Deficiency.WallEndpoints
