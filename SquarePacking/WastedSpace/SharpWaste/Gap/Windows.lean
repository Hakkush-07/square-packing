module

public import SquarePacking.WastedSpace.SharpWaste.Gap.History
public import SquarePacking.WastedSpace.SharpWaste.Gap.Averaging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A moving window applied to the accumulated phase
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- The occupancy identity charges fractional errors without thickening
the exceptional set. It is valid even when that set is highly fragmented. -/
theorem moving_window (l : ℝ) (f : ℝ → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ x, ∫⁻ t in Icc 0 l, f (x + t)) = ENNReal.ofReal l * ∫⁻ x, f x := by
  have h : Measurable (Function.uncurry fun x t : ℝ => f (x + t)) :=
    mf.comp (measurable_fst.add measurable_snd)
  rw [lintegral_lintegral_swap h.aemeasurable]
  simp_rw [lintegral_add_right_eq_self f]
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

/-- Compare any two arguments from the same moving averaging interval. -/
theorem pair_variation {Q q : ℝ → ℝ} (cq : Continuous q)
    (dQ : ∀ x, HasDerivAt Q (q x) x) {l u v : ℝ} (x : ℝ)
    (a : u ∈ Icc 0 l) (b : v ∈ Icc 0 l) :
    ENNReal.ofReal |Q (x + u) - Q (x + v)| ≤ ∫⁻ t in Icc 0 l, ‖q (x + t)‖ₑ := by
  have der (t : ℝ) : HasDerivAt (fun y => Q (x + y)) (q (x + t)) t := by
    simpa [Function.comp_def] using (dQ (x + t)).comp t ((hasDerivAt_id' t).const_add x)
  have cont : Continuous (fun t => q (x + t)) := cq.comp (continuous_const.add continuous_id')
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (cont.intervalIntegrable v u), ← Real.norm_eq_abs,
    intervalIntegral.norm_integral_eq_norm_integral_uIoc, ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply lintegral_mono_set
  rintro t ⟨lt,le⟩
  exact ⟨(le_min b.1 a.1).trans lt.le,le.trans (max_le b.2 a.2)⟩

/-- The estimate for the accumulated correction Q. The probability law
can also select a subset of pairs. There is no factor for flight duration. -/
theorem averaged_variation {Q q : ℝ → ℝ} (cq : Continuous q)
    (dQ : ∀ x, HasDerivAt Q (q x) x) {l : ℝ}
    (μ : Measure Point) [IsProbabilityMeasure μ]
    (support : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) l ×ˢ Icc (0 : ℝ) l) :
    (∫⁻ x : ℝ, ∫⁻ z, ENNReal.ofReal |Q (x + z.1) - Q (x + z.2)| ∂μ) ≤
      ENNReal.ofReal l * ∫⁻ x, ‖q x‖ₑ := by
  rw [← moving_window l _ cq.measurable.eNorm]
  apply lintegral_mono
  intro x
  have h := lintegral_mono_ae (f := fun z : Point =>
    ENNReal.ofReal |Q (x + z.1) - Q (x + z.2)|)
    (g := fun _ => ∫⁻ t in Icc 0 l, ‖q (x + t)‖ₑ)
    (support.mono fun _ hz => pair_variation cq dQ x hz.1 hz.2)
  simpa only [lintegral_const,measure_univ,mul_one] using h

/-- The correction in the high frame is exact for a signed angle. -/
theorem high_speed (γ : ℝ) (h : Real.cos γ ≠ 0) :
    Real.sin γ * Real.tan γ - (1 / Real.cos γ - 1) = 1 - Real.cos γ := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  linarith [Real.sin_sq_add_cos_sq γ]

end SquarePacking.WastedSpace.SharpWaste.Gap
