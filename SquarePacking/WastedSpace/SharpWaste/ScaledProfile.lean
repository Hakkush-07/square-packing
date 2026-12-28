module

public import SquarePacking.WastedSpace.SharpWaste.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Longitudinal profiles after rescaling

Total variation does not increase on rescaling a section. Its integral
over the transverse variable gains one power of the scale.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {F : Point → ℂ} {B : ℝ → ℝ} {e R : ℝ}

/-- Use scaled section coordinates on the square of half-side R. -/
def scaledPhase (F : Point → ℂ) (e : ℝ) (p : Point) : ℂ :=
  F (p.1 / e, p.2 / e)

theorem measurable_scaledPhase (hf : Measurable F) (e : ℝ) : Measurable (scaledPhase F e) :=
  hf.comp ((measurable_fst.div_const e).prodMk (measurable_snd.div_const e))

theorem integral_span_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (he : 0 < e) (hr : 0 ≤ R) :
    (∫ x in spanI R, f (x / e)) = e • ∫ y in spanI (R / e), f y := by
  unfold spanI
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hr),
    intervalIntegral.integral_comp_div f he.ne', neg_div,
    intervalIntegral.integral_of_le (neg_le_self (div_nonneg hr he.le)),
    integral_Icc_eq_integral_Ioc]

theorem lineProfile_scaled (F : Point → ℂ) (he : 0 < e) (hr : 0 ≤ R) (x : ℝ) :
    lineProfile (scaledPhase F e) R x = lineProfile F (R / e) (x / e) := by
  unfold lineProfile scaledPhase
  rw [integral_span_div (fun t => F (x / e, t)) he hr, smul_smul,
    ← mul_div_assoc, inv_div, div_eq_mul_inv e, mul_comm e]

theorem VariationBound.scale (h : VariationBound F (R / e) B) (he : 0 < e) (hr : 0 ≤ R) :
    VariationBound (scaledPhase F e) R (fun x => B (x / e)) := by
  refine ⟨fun _ => h.nonneg _, ?_, ?_⟩
  · have hi : IntervalIntegrable B volume (-(R / e)) (R / e) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le
        (neg_le_self (div_nonneg hr he.le))).mpr h.integrable
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hr)).mp
    have hdiv := hi.comp_mul_right (c := e⁻¹)
    simpa only [div_inv_eq_mul, neg_mul, div_mul_cancel₀ _ he.ne', ← div_eq_mul_inv] using hdiv
  · have maps : MapsTo (fun t => t / e) (spanI R) (spanI (R / e)) := by
      intro t ht
      exact ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right ht.1 he.le,
        div_le_div_of_nonneg_right ht.2 he.le⟩
    intro x hx
    exact (eVariationOn.comp_le_of_monotoneOn (fun t => F (x / e, t)) (fun t => t / e)
      (fun _ _ _ _ h => div_le_div_of_nonneg_right h he.le) maps).trans (h.variation _ (maps hx))

/-- The scaled error is bounded by the physical variation integral
times the scaled side length and the transverse scale. -/
theorem VariationBound.scaled_profile (h : VariationBound F (R / e) B) (he : 0 < e)
    (hr : 0 < R) (hf : Measurable F) (hu : ∀ p, ‖F p‖ = 1) :
    (∫ p in box 0 R, profileError (scaledPhase F e) R p) ≤
      2 * R * (e * ∫ x in spanI (R / e), B x) := by
  have cost := (h.scale he hr.le).integral_profile hr (measurable_scaledPhase hf e)
    (fun _ => hu _)
  rwa [integral_span_div B he hr.le, smul_eq_mul] at cost

end SquarePacking.WastedSpace.SharpWaste
