module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Corners
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging the corner test over one vertical period
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Fourier

/-- Exact cancellation on one period, for either sign of the common tilt. -/
theorem strip_period {p a l : ℝ} (pl : 0 < l) (period : p * l = 1 ∨ p * l = -1) :
    (∫ y in Icc a (a + l), mode p y) = 0 := by
  have pn : p ≠ 0 := by intro e; simp [e] at period
  have eq : gridPhase (p * l) = 1 := by
    rcases period with e | e
    · rw [e]
      simpa using gridPhase_intCast 1
    rw [e]
    simpa using gridPhase_intCast (-1)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : a ≤ a + l),
    integral_mode_eq pn,mode,mode,mul_add,gridPhase_add,eq,mul_one,sub_self,zero_div]

/-- The oscillation factor in the corner test has mean at least one,
even with the other height fixed. A strip may have either sign of p. -/
theorem strip_oscillation {p a l : ℝ} (pl : 0 < l) (period : p * l = 1 ∨ p * l = -1)
    (j : ℝ) :
    l ≤ ∫ y in Icc a (a + l), ‖mode p y - mode p j‖ := by
  have h := norm_integral_le_integral_norm (μ := volume.restrict (Icc a (a + l)))
    (fun y => mode p y - mode p j)
  rw [integral_sub ((continuous_mode p).continuousOn.integrableOn_compact isCompact_Icc)
    (integrableOn_const (measure_Icc_lt_top.ne)), strip_period pl period,
    setIntegral_const,zero_sub,norm_neg,norm_smul,norm_mode,mul_one,
    Real.norm_of_nonneg measureReal_nonneg,Real.volume_real_Icc] at h
  simpa [pl.le] using h

/-- Transfer a product bound to the ideal horizontal factor and column
phases. The three additive errors may depend on all the sampled points. -/
theorem replace_phases (x y u v A C B D : ℂ)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nb : ‖B‖ = 1) (nd : ‖D‖ = 1) :
    ‖y - x‖ * ‖v - u‖ ≤ ‖C - A‖ * ‖D - B‖ +
      2 * (‖v - D‖ + ‖B - u‖ + ‖y - C‖ + ‖A - x‖) := by
  have h (a b c d : ℂ) : ‖a - b‖ ≤ ‖c - d‖ + (‖a - c‖ + ‖d - b‖) := by
    rw [show a - b = c - d + (a - c + (d - b)) by ring]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  have a : ‖y - x‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [nx,ny]; norm_num)
  have b : ‖D - B‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [nd,nb]; norm_num)
  linarith only [mul_le_mul_of_nonneg_left (h v u D B) (norm_nonneg (y - x)),
    mul_le_mul_of_nonneg_right (h y x C A) (norm_nonneg (D - B)),
    mul_le_mul_of_nonneg_right a (add_nonneg (norm_nonneg (v - D)) (norm_nonneg (B - u))),
    mul_le_mul_of_nonneg_right b (add_nonneg (norm_nonneg (y - C)) (norm_nonneg (A - x)))]

/-- Independent column samples, independent also of the oscillation
factor, yield a single unit phase with the same mean error bound. -/
theorem common_phase {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℂ) (unit : ∀ x, ‖f x‖ = 1)
    (ig : Integrable (fun z : α × α => ‖f z.2 - f z.1‖) (μ.prod μ))
    (g : β → ℝ) (osc : 1 ≤ ∫ y, g y ∂ν) (E : ℝ)
    (cost : (∫ z, ‖f z.1.2 - f z.1.1‖ * g z.2 ∂(μ.prod μ).prod ν) ≤ E) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (∫ x, ‖f x - c‖ ∂μ) ≤ E := by
  obtain ⟨a,ha⟩ := exists_le_integral ig.integral_prod_left
  refine ⟨f a,unit a,ha.trans ?_⟩
  rw [integral_prod_mul (fun z : α × α => ‖f z.2 - f z.1‖) g,integral_prod _ ig] at cost
  exact le_trans (le_mul_of_one_le_right (integral_nonneg fun _ =>
    integral_nonneg fun _ => norm_nonneg _) osc) cost

end SquarePacking.WastedSpace.SharpWaste.Gap
