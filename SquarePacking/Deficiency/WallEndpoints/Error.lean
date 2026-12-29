module

public import SquarePacking.Deficiency.WallEndpoints.Model
public import SquarePacking.WastedSpace.SharpWaste.SectionTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Controlling the measured slope from the phase fit

The two moments use the same uncut trace, so the error is charged
against one integral over the full short window. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope PhysicalWindows

variable {w : ℝ → ℝ} {D m L N s U : ℝ} {c : ℂ} {Z : ℝ → ℂ}

private theorem mean_fit (T : Trace Z) (unit : ∀ x, ‖Z x‖ = 1) (hc : ‖c‖ = 1)
    (pm : 0 < m) (int : Integrable w) (supp : ∀ x ∉ Icc 0 U, w x = 0)
    (size : ∀ x, |w x| ≤ L) (s : ℝ) :
    ‖average w m Z - average w m (sectionPhase c s)‖ ≤
      L * (∫ x in Icc 0 U, sectionError Z c s x) / m := by
  let Y := sectionPhase c s
  have diff : moment w Z - moment w Y = ∫ x in Icc 0 U, (w x : ℂ) * (Z x - Y x) := by
    have off (x : ℝ) (hx : x ∉ Icc 0 U) : (w x : ℂ) * (Z x - Y x) = 0 := by
      simp [supp x hx]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero off, moment, moment,
      ← integral_sub (T.integrable int) ((phase_trace hc s).integrable int)]
    simp only [mul_sub, Y]
  rw [ShortSlope.average, ShortSlope.average, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos pm, diff, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ pm.le
  apply norm_integral_le_of_norm_le
    ((integrableOn_sectionError T.meas unit hc s measure_Icc_lt_top.ne).const_mul L)
  exact ae_of_all _ fun x => by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (size x) (norm_nonneg _)

theorem slope_fit (W : Kernel w D m L N) (hd : 0 ≤ D) (len : D ≤ U)
    (T : Trace Z) (unit : ∀ x, ‖Z x‖ = 1) (hc : ‖c‖ = 1) (s : ℝ) :
    |slope w m Z - slope w m (sectionPhase c s)| ≤
      (L + 2 * Real.pi * |s|) * (∫ x in Icc 0 U, sectionError Z c s x) / m := by
  have weight := mean_fit (U := U) T unit hc W.pos W.int
    (fun x hx => W.support x (fun h => hx ⟨h.1, h.2.trans len⟩))
    (fun x => (abs_of_nonneg (W.range x).1).trans_le (W.range x).2) s
  have change := mean_fit (U := U) (w := fun x => -deriv w x) T unit hc W.pos W.int_deriv.neg
    (fun x hx => by
      rw [W.zero_deriv x (fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩), neg_zero])
    (fun x => by rw [abs_neg]; exact W.bound_deriv x) s
  have speed : ‖average (fun x => -deriv w x) m (sectionPhase c s)‖ ≤
      2 * Real.pi * |s| := by
    rw [phase_derivative W hd hc, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_of_le_one_left (by positivity) ((phase_trace hc s).norm_mean W.toPadded)
  unfold ShortSlope.slope
  apply (projection_error _ _ _ _ (T.norm_mean W.toPadded)).trans
  exact (add_le_add change (mul_le_mul weight speed (norm_nonneg _)
    ((norm_nonneg _).trans weight))).trans_eq (by ring)

theorem shift_error (Z : ℝ → ℂ) (c : ℂ) (s a : ℝ) (hu : 0 ≤ U) :
    (∫ x in Icc 0 U, sectionError (fun y => Z (a + y)) (sectionPhase c s a) s x) =
      ∫ x in Icc a (a + U), sectionError Z c s x := by
  have eq (x : ℝ) : sectionError (fun y => Z (a + y)) (sectionPhase c s a) s x =
      sectionError Z c s (a + x) := by
    simp only [sectionError, sectionPhase, add_mul, gridPhase_add, mul_assoc]
  simp_rw [eq]
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu, intervalIntegral.integral_comp_add_left
      (sectionError Z c s) a, add_zero, intervalIntegral.integral_of_le (by linarith)]

/-- One coefficient for the trace error, independent of the angle band. -/
def fitCost (B : ℝ) := 18 * (B + 1) * (1 + 12 * Real.pi) + 1

theorem slope_error {α e B k : ℝ} (pu : 0 < U) (hd : 0 ≤ D) (len : D ≤ U)
    (pb : 0 < B) (pe : 0 < e) (pa : 0 < α) (mass : U / 2 ≤ m)
    (W : Kernel w D m (B / U) N) (T : Trace Z) (unit : ∀ x, ‖Z x‖ = 1)
    (hc : ‖c‖ = 1) (size : |s| ≤ k * e) (small : 2 * Real.pi * k * e * U ≤ 1)
    (loss : 4 * Real.pi * k ^ 2 * e * U ≤ α)
    (fit : (∫ x in Icc 0 U, sectionError Z c s x) ≤
      (1 + 12 * Real.pi) * α * e * (3 * U) ^ 2) :
    |slope w m Z - s| ≤ fitCost B * α * e := by
  apply (abs_sub_le _ (slope w m (sectionPhase c s)) _).trans
  apply (add_le_add (slope_fit W hd len T unit hc s) (phase_loss W hd hc s)).trans
  have speed : B / U + 2 * Real.pi * |s| ≤ (B + 1) / U := by
    rw [add_div]
    apply add_le_add le_rfl
    rw [le_div_iff₀ pu]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size
      (by positivity : 0 ≤ 2 * Real.pi)) pu.le).trans (by linarith only [small])
  have main := mul_le_mul speed fit (integral_nonneg (fun x => norm_nonneg _)) (by positivity)
  have paid := div_le_div₀ (by positivity) main (by positivity : 0 < U / 2) mass
  have last : 4 * Real.pi * D * |s| ^ 2 ≤ α * e := by
    calc
      _ ≤ 4 * Real.pi * U * (k * e) ^ 2 := by gcongr
      _ = 4 * Real.pi * k ^ 2 * e * U * e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right loss pe.le
  apply (add_le_add paid last).trans_eq
  unfold fitCost
  field_simp
  ring

end SquarePacking.Deficiency.WallEndpoints
