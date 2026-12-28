module

public import SquarePacking.WastedSpace.SharpWaste.WindowLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform variation of a field on a moving interval

Differentiate the field times the Jacobian. Integration in the
initial labels cancels the Jacobian, so the resulting charge is a
physical area integral.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {t₀ : ℝ}

def labelMass (F : TransverseFlow v t₀) (w : Point → ℝ) (l r y : ℝ) :=
  ∫ u in Icc l r, w (F.position u y, u) * F.jacobian u y

theorem label_mass (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    {w : Point → ℝ} (cw : Continuous w) (a b : ℝ) {l r : ℝ} (lr : l ≤ r) :
    IntegrableOn (labelMass F w l r) (Icc a b) ∧
    (∫ y in Icc a b, labelMass F w l r y) = Restart.swept F w a b l r := by
  let W := fun p : Point => w (F.position p.1 p.2, p.1) * F.jacobian p.1 p.2
  have ca : Continuous W := (cw.comp (F.continuous_position.prodMk continuous_fst)).mul
    (F.continuous_jacobian hv)
  have int : Integrable W ((volume.restrict (Icc l r)).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ca.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine ⟨int.integral_prod_right, ?_⟩
  unfold labelMass Restart.swept
  rw [intervalIntegral.integral_of_le lr, ← integral_Icc_eq_integral_Ioc,
    ← integral_prod_symm W int, integral_prod W int]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  dsimp only
  rw [← section_image F]
  have der (y) (_ : y ∈ Icc a b) :=
    (F.hasDerivAt_position hv u y).hasDerivWithinAt (s := Icc a b)
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc der
    (F.bijective u).injective.injOn]
  exact integral_congr_ae (ae_of_all _ fun y => by
    simp only [smul_eq_mul, W, abs_of_pos (F.jacobian_pos _ _), mul_comm])

theorem material_variation (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (speed : ∀ p, ‖v p‖ ≤ 1) {f w : Point → ℝ}
    (cf : ContDiff ℝ 1 f) (cw : Continuous w) (nw : ∀ p, 0 ≤ w p)
    (cap : ∀ p, |f p| ≤ 1)
    (grad : ∀ p, ‖fderiv ℝ f p‖ + |transverseDerivative v p| ≤ w p)
    {t l r : ℝ} (anchor : t₀ ∈ Icc l r) (ht : t ∈ Icc l r) (y : ℝ) :
    |f (F.position t y, t) * F.jacobian t y - f (y, t₀)| ≤ labelMass F w l r y := by
  let p := fun u => (F.position u y, u)
  let J := fun u => F.jacobian u y
  let X := fun u => f (p u) * J u
  let g := fun u => fderiv ℝ f (p u) (v (p u), 1)
  let Y := fun u => g u * J u + f (p u) * (transverseDerivative v (p u) * J u)
  have cp : Continuous p := (F.continuous_trajectory y).prodMk continuous_id'
  have cj : Continuous J := (F.continuous_jacobian hv).comp (continuous_id'.prodMk continuous_const)
  have cg : Continuous g := ((cf.continuous_fderiv one_ne_zero).comp cp).clm_apply
    ((hv.continuous.comp cp).prodMk continuous_const)
  have cy : Continuous Y := (cg.mul cj).add ((cf.continuous.comp cp).mul
    (((continuous_transverseDerivative hv).comp cp).mul cj))
  have der (u) : HasDerivAt X (Y u) u := by
    have dp : HasDerivAt p (v (p u), 1) u := (F.velocity u y).prodMk (hasDerivAt_id' u)
    exact (((cf.differentiable_one (p u)).hasFDerivAt.comp_hasDerivAt u dp).mul
      (F.hasDerivAt_jacobian_time hv u y))
  have eq : ∫ u in t₀..t, Y u = X t - f (y, t₀) := by
    simpa only [X, J, p, F.initial, F.jacobian_initial, mul_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
        (cy.intervalIntegrable (μ := volume) t₀ t)
  change |X t - _| ≤ _
  rw [← eq, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  have cmp (u) : ‖Y u‖ ≤ w (p u) * J u := by
    have h := (fderiv ℝ f (p u)).le_opNorm (v (p u), 1)
    rw [Prod.norm_mk, norm_one, max_eq_right (speed _), mul_one, Real.norm_eq_abs] at h
    have jp : 0 < J u := F.jacobian_pos _ _
    rw [Real.norm_eq_abs]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos jp]
    apply (add_le_add (mul_le_mul_of_nonneg_right h jp.le)
      (mul_le_of_le_one_left (by positivity) (cap _))).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (grad _) jp.le
  have ci := ((cw.comp cp).mul cj).integrableOn_Icc (μ := volume) (a := l) (b := r)
  apply le_trans _ (setIntegral_mono_set ci (ae_of_all _ fun u =>
    mul_nonneg (nw _) (F.jacobian_pos u y).le)
    (Filter.Eventually.of_forall fun _ hu => ⟨(le_min anchor.1 ht.1).trans hu.1.le,
      hu.2.trans (max_le anchor.2 ht.2)⟩) (s := uIoc t₀ t))
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (ci.mono_set (fun _ hu => ⟨(le_min anchor.1 ht.1).trans hu.1.le,
      hu.2.trans (max_le anchor.2 ht.2)⟩)) (ae_of_all _ cmp)

end SquarePacking.WastedSpace.SharpWaste
