module

public import SquarePacking.WastedSpace.SharpWaste.TubeVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One distortion budget for all sections of a moving interval

Integrate the absolute Jacobian derivative over the entire lifetime,
using the anchor as reference. Its total is exactly the transverse
variation of the velocity over the swept interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {t₀ : ℝ}

def windowCost (F : TransverseFlow v t₀) (x z l r : ℝ) (f : Point → ℝ) : ℝ :=
  ∫ u in Icc l r, ∫ y in Icc (F.position u x) (F.position u z),
    |transverseDerivative f (y, u)|

theorem tube_le_window (F : TransverseFlow v t₀) {f : Point → ℝ} (hf : ContDiff ℝ 1 f)
    {x z l r t : ℝ} (hx : x ≤ z) (anchor : t₀ ∈ Icc l r) (ht : t ∈ Icc l r) :
    tubeVariation F x z t f ≤ windowCost F x z l r f :=
  setIntegral_mono_set (continuous_section_variation F hf hx).integrableOn_Icc
    (ae_of_all _ fun _ => integral_nonneg fun _ => abs_nonneg _)
    (Filter.Eventually.of_forall (Icc_subset_Icc (le_min anchor.1 ht.1)
      (max_le anchor.2 ht.2)))

theorem section_image (F : TransverseFlow v t₀) (u x z : ℝ) :
    F.position u '' Icc x z = Icc (F.position u x) (F.position u z) :=
  (F.sectionEquiv u).image_Icc x z

theorem window_distortion (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (x z : ℝ) {l r : ℝ} (anchor : t₀ ∈ Icc l r) :
    ∃ J : ℝ → ℝ, IntegrableOn J (Icc x z) ∧ (∀ y, 0 ≤ J y) ∧
      (∫ y in Icc x z, J y) = windowCost F x z l r v ∧
      ∀ t ∈ Icc l r, ∀ y, |F.jacobian t y - 1| ≤ J y := by
  let A := fun p : Point =>
    transverseDerivative v (F.position p.1 p.2, p.1) * F.jacobian p.1 p.2
  have ca : Continuous A := ((continuous_transverseDerivative hv).comp
    (F.continuous_position.prodMk continuous_fst)).mul (F.continuous_jacobian hv)
  let W := fun p => |A p|
  let J := fun y => ∫ u in Icc l r, W (u, y)
  have int : Integrable W ((volume.restrict (Icc l r)).prod (volume.restrict (Icc x z))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ca.abs.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine ⟨J, int.integral_prod_right, fun _ => integral_nonneg fun _ => abs_nonneg _, ?_, ?_⟩
  · unfold J windowCost
    rw [← integral_prod_symm W int, integral_prod W int]
    apply integral_congr_ae
    apply ae_of_all
    intro u
    dsimp only
    rw [← section_image F]
    have der (y) (_ : y ∈ Icc x z) :=
      (F.hasDerivAt_position hv u y).hasDerivWithinAt (s := Icc x z)
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc der
      (F.bijective u).injective.injOn]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp only [smul_eq_mul, W, A, abs_mul, mul_comm]
  intro t ht y
  have hc : Continuous (fun u => A (u, y)) := ca.comp (continuous_id'.prodMk continuous_const)
  have eq : (∫ u in t₀..t, A (u, y)) = F.jacobian t y - 1 := by
    simpa only [A, F.jacobian_initial] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => F.hasDerivAt_jacobian_time hv u y) (hc.intervalIntegrable (μ := volume) t₀ t)
  rw [← eq, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  simp_rw [Real.norm_eq_abs]
  exact setIntegral_mono_set hc.abs.integrableOn_Icc (ae_of_all _ fun _ => abs_nonneg _)
    (Filter.Eventually.of_forall fun _ hu => ⟨(le_min anchor.1 ht.1).trans hu.1.le,
      hu.2.trans (max_le anchor.2 ht.2)⟩)

theorem window_width (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    {x z l r t : ℝ} (hx : x ≤ z) (anchor : t₀ ∈ Icc l r) (ht : t ∈ Icc l r) :
    |(F.position t z - F.position t x) - (z - x)| ≤ windowCost F x z l r v := by
  rw [show F.position t z - F.position t x - (z - x) =
    F.position t z - z - (F.position t x - x) by ring]
  exact (position_variation F hv t (right_mem_Icc.mpr hx)).trans
    (tube_le_window F hv hx anchor ht)

end SquarePacking.WastedSpace.SharpWaste
