module

public import SquarePacking.WastedSpace.SharpWaste.ProfileDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A unit constant and a test witnessing oscillation

Take the closest point on the unit circle to the mean of the profile.
The error from this normalization is paid for by the very same test
and the variation on each individual line.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private theorem unit_near (c : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖c - u‖ ≤ ‖c - z‖ := by
  by_cases hc : c = 0
  · subst c
    exact ⟨1, norm_one, fun z hz => by simp [hz]⟩
  let u := c / (‖c‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hc)]
  refine ⟨u, hu, ?_⟩
  intro z hz
  have eq : c - u = (‖c‖ - 1 : ℝ) • u := by
    rw [sub_smul, one_smul, Complex.real_smul]
    unfold u
    rw [mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hc)]
  rw [eq, norm_smul, hu, mul_one, Real.norm_eq_abs, ← hz]
  exact abs_norm_sub_norm_le c z

variable {F : Point → ℂ} {R : ℝ} {B : ℝ → ℝ}

/-- The same unit constant works over the full span, before taking traces. -/
theorem VariationBound.exists_unit_test (h : VariationBound F R B) (hr : 0 < R)
    (mf : Measurable F) (hf : ∀ p, ‖F p‖ = 1) :
    ∃ a c, DiagonalTest R 1 a ∧ ‖c‖ = 1 ∧
      (∫ x in spanI R, ‖lineProfile F R x - c‖) ≤
        4 * ‖profileTest a F R‖ + ∫ x in spanI R, B x := by
  let g := lineProfile F R
  let m := spanMean R g
  have ng : ∀ x, ‖g x‖ ≤ 1 := norm_lineProfile_le hr hf
  have mg : Measurable g := measurable_lineProfile mf R
  obtain ⟨a, ha, pairing⟩ := exists_deviation_test hr mg ng
  obtain ⟨c, hc, best⟩ := unit_near m
  refine ⟨a, c, ha, hc, ?_⟩
  have comp (x) (hx : x ∈ spanI R) : ‖g x - c‖ ≤ 2 * ‖g x - m‖ + B x := by
    have mid : (0 : ℝ) ∈ spanI R := ⟨by linarith, hr.le⟩
    have cost : ‖F (x, 0) - g x‖ ≤ B x := h.profile hr mf hf hx mid
    have near := (best _ (hf (x, 0))).trans (norm_sub_le_norm_sub_add_norm_sub m (g x) _)
    rw [norm_sub_rev m (g x), norm_sub_rev (g x) (F (x, 0))] at near
    linarith only [cost, near, norm_sub_le_norm_sub_add_norm_sub (g x) m c]
  have int (z : ℂ) : IntegrableOn (fun x => ‖g x - z‖) (spanI R) :=
    ((integrableOn_unit_span R mg ng).sub (integrableOn_const measure_Icc_lt_top.ne)).norm
  have bd : IntegrableOn (fun x => 2 * ‖g x - m‖) (spanI R) := (int m).const_mul _
  apply (setIntegral_mono_on (int c) (bd.add h.integrable)
    (show MeasurableSet (spanI R) from measurableSet_Icc) comp).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add bd h.integrable, integral_const_mul]
  change 2 * (∫ x in spanI R, ‖g x - spanMean R g‖) + _ = _
  rw [pairing]
  change 2 * (2 * ‖profileTest a F R‖) + _ = _
  ring

/-- Integrate the discrepancy from a unit constant using physical lines. -/
theorem VariationBound.area_unit (h : VariationBound F R B) (hr : 0 < R)
    (mf : Measurable F) (hf : ∀ p, ‖F p‖ = 1) (c : ℂ) :
    (∫ p in box 0 R, ‖F p - c‖) ≤
      2 * R * ((∫ x in spanI R, B x) + ∫ x in spanI R, ‖lineProfile F R x - c‖) := by
  let f := fun x => ‖lineProfile F R x - c‖
  have if' : IntegrableOn f (spanI R) :=
    ((integrableOn_unit_span R (measurable_lineProfile mf R) (norm_lineProfile_le hr hf)).sub
      (integrableOn_const measure_Icc_lt_top.ne)).norm
  have i : IntegrableOn (fun x => B x + f x) (spanI R) := h.integrable.add if'
  let : IsFiniteMeasure (volume.restrict (spanI R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have im := i.comp_fst (volume.restrict (spanI R))
  have ib : IntegrableOn (fun p : Point => B p.1 + f p.1) (box 0 R) := by
    rw [IntegrableOn, restrict_centered_box]
    exact im
  have est (p : Point) (hp : p ∈ box 0 R) : ‖F p - c‖ ≤ B p.1 + f p.1 := by
    rw [centered_box] at hp
    exact (norm_sub_le_norm_sub_add_norm_sub _ (lineProfile F R p.1) _).trans
      (add_le_add (h.profile hr mf hf hp.1 hp.2) le_rfl)
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ib
    ((ae_restrict_mem (measurableSet_box 0 R)).mono est)).trans_eq
  rw [restrict_centered_box, integral_prod_symm _ im]
  simp only [setIntegral_const, length_spanI hr.le, smul_eq_mul, integral_add h.integrable if', f]

end SquarePacking.WastedSpace.SharpWaste
