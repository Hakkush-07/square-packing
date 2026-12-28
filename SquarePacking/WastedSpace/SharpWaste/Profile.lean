module

public import SquarePacking.WastedSpace.SharpWaste.RotatedVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Longitudinal averages of phases

The distance to the average on a line is bounded at every point by
the same variation majorant. This controls both the area integral and
arbitrary choices of traces along the sections.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {F : Point → ℂ} {R : ℝ} {B : ℝ → ℝ}

/-- Mean in the second variable, a function of the first variable alone. -/
def lineProfile (F : Point → ℂ) (R x : ℝ) : ℂ :=
  (2 * R)⁻¹ • ∫ t in spanI R, F (x, t)

theorem measurable_lineProfile (hf : Measurable F) (R : ℝ) :
    Measurable (lineProfile F R) := by
  let : IsFiniteMeasure (volume.restrict (spanI R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact (measurable_const (a := (2 * R)⁻¹)).smul (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (spanI R))).measurable

theorem norm_lineProfile_le (hr : 0 < R) (hu : ∀ p, ‖F p‖ = 1) (x : ℝ) :
    ‖lineProfile F R x‖ ≤ 1 := by
  have h := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (s := spanI R)
    (f := fun t => F (x, t)) measure_Icc_lt_top (ae_of_all _ fun t => (hu (x, t)).le)
  rw [length_spanI hr.le, one_mul] at h
  rw [lineProfile, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

/-- Pointwise deviation, with no exceptional set of longitudinal positions. -/
theorem VariationBound.profile (h : VariationBound F R B) (hr : 0 < R)
    (hf : Measurable F) (hu : ∀ p, ‖F p‖ = 1) {x t : ℝ} (hx : x ∈ spanI R)
    (ht : t ∈ spanI R) : ‖F (x, t) - lineProfile F R x‖ ≤ B x := by
  have hi : IntegrableOn (fun y => F (x, y)) (spanI R) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
      (hf.comp (measurable_const.prodMk measurable_id')).aestronglyMeasurable
      (ae_of_all _ fun y => (hu (x, y)).le)
  have point : ∀ᵐ y ∂volume.restrict (spanI R), ‖F (x, t) - F (x, y)‖ ≤ B x := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (spanI R) from measurableSet_Icc)] with y hy
    have cmp := (eVariationOn.edist_le (fun u => F (x, u)) ht hy).trans (h.variation x hx)
    rw [edist_dist, dist_eq_norm] at cmp
    exact (ENNReal.ofReal_le_ofReal_iff (h.nonneg x)).mp cmp
  have cost := norm_setIntegral_le_of_norm_le_const_ae (s := spanI R) measure_Icc_lt_top point
  have ic : IntegrableOn (fun _ => F (x, t)) (spanI R) := integrableOn_const measure_Icc_lt_top.ne
  rw [integral_sub ic hi, setIntegral_const,
    length_spanI hr.le] at cost
  have hp : 0 < 2 * R := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [mul_comm, ← Real.norm_of_nonneg hp.le, ← norm_smul, smul_sub, lineProfile,
    smul_inv_smul₀ hp.ne', Real.norm_of_nonneg hp.le]
  exact cost

def profileError (F : Point → ℂ) (R : ℝ) (p : Point) : ℝ :=
  ‖F p - lineProfile F R p.1‖

theorem integrableOn_profileError (hr : 0 < R) (hf : Measurable F) (hu : ∀ p, ‖F p‖ = 1) :
    IntegrableOn (profileError F R) (box 0 R) := by
  have hm : Measurable (profileError F R) :=
    (hf.sub ((measurable_lineProfile hf R).comp measurable_fst)).norm
  apply (integrableOn_const (C := (2 : ℝ)) (compact_box 0 R).measure_ne_top).mono'
    hm.aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [profileError, Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le ..).trans (by linarith [hu p, norm_lineProfile_le hr hu p.1])

/-- Integrating the pointwise estimate costs exactly one side length. -/
theorem VariationBound.integral_profile (h : VariationBound F R B) (hr : 0 < R)
    (hf : Measurable F) (hu : ∀ p, ‖F p‖ = 1) :
    (∫ p in box 0 R, profileError F R p) ≤ 2 * R * ∫ x in spanI R, B x := by
  let : IsFiniteMeasure (volume.restrict (spanI R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have im := h.integrable.comp_fst (volume.restrict (spanI R))
  have ib : IntegrableOn (fun p : Point => B p.1) (box 0 R) := by
    rw [IntegrableOn, restrict_centered_box]; exact im
  apply (setIntegral_mono_on (integrableOn_profileError hr hf hu) ib (measurableSet_box 0 R)
    (fun p hp => h.profile hr hf hu ((centered_box R ▸ hp : p ∈ spanI R ×ˢ spanI R).1)
      (centered_box R ▸ hp : p ∈ spanI R ×ˢ spanI R).2)).trans_eq
  rw [restrict_centered_box, integral_prod_symm _ im]
  simp only [setIntegral_const, length_spanI hr.le, smul_eq_mul]

theorem VariationBound.integrated (h : VariationBound F R B) :
    (∫⁻ x in spanI R, eVariationOn (fun t => F (x, t)) (spanI R)) ≤
      ENNReal.ofReal (∫ x in spanI R, B x) := by
  rw [ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ h.nonneg)]
  exact setLIntegral_mono' (show MeasurableSet (spanI R) from measurableSet_Icc) h.variation

end SquarePacking.WastedSpace.SharpWaste
