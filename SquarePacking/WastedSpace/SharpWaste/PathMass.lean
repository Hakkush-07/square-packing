module

public import SquarePacking.WastedSpace.SharpWaste.PackingWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distortion and variation along one path

Weight the swept density with the Jacobian, even on labels where
the Jacobian may get small. This keeps the mass identity exact.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {t₀ : ℝ}

theorem path_variation (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (speed : ∀ p, ‖v p‖ ≤ 1) {f w : Point → ℝ} {C : ℝ}
    (cf : ContDiff ℝ 1 f) (cw : Continuous w) (nw : ∀ p, 0 ≤ w p) (hc : 0 ≤ C)
    (cap : ∀ p, |f p| ≤ 1)
    (grad : ∀ p, ‖fderiv ℝ f p‖ + |transverseDerivative v p| ≤ C * w p)
    {t l r : ℝ} (anchor : t₀ ∈ Icc l r) (ht : t ∈ Icc l r) (y : ℝ) :
    |f (F.position t y, t) * F.jacobian t y - f (y, t₀)| ≤ C * labelMass F w l r y := by
  have h := material_variation F hv speed cf (continuous_const.mul cw)
    (fun p => mul_nonneg hc (nw p)) cap grad anchor ht y
  simpa only [labelMass, Pi.mul_apply, mul_assoc, integral_const_mul] using h

theorem path_distortion (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (speed : ∀ p, ‖v p‖ ≤ 1) {w : Point → ℝ} {C : ℝ}
    (cw : Continuous w) (nw : ∀ p, 0 ≤ w p) (hc : 0 ≤ C)
    (grad : ∀ p, |transverseDerivative v p| ≤ C * w p)
    {t l r : ℝ} (anchor : t₀ ∈ Icc l r) (ht : t ∈ Icc l r) (y : ℝ) :
    |F.jacobian t y - 1| ≤ C * labelMass F w l r y := by
  simpa only [one_mul] using path_variation F hv speed (f := fun _ => (1 : ℝ))
    contDiff_const cw nw hc (by simp) (fun p => by simpa using grad p) anchor ht y

theorem labelMass_nonneg (F : TransverseFlow v t₀) {w : Point → ℝ} (nw : ∀ p, 0 ≤ w p)
    (l r y : ℝ) : 0 ≤ labelMass F w l r y :=
  integral_nonneg fun u => mul_nonneg (nw _) (F.jacobian_pos u y).le

theorem path_holes (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (speed : ∀ p, ‖v p‖ ≤ 1) {l r y t : ℝ} (time : l + 1 ≤ r)
    (jac : ∀ u ∈ Icc l r, 1 / 2 ≤ F.jacobian u y) (ht : t ∈ Icc l r)
    {ι : Type*} (tile : ι → UnitSquare) (d : TransportDirection) :
    wasteAt tile (d.physical (F.position t y, t)) ≤
      2 * labelMass F (windowDensity tile ∘ d.physical) l r y := by
  let w := windowDensity tile ∘ d.physical
  let p := fun u => (F.position u y, u)
  let a := max l (t - 1)
  have al : l ≤ a := le_max_left ..
  have ar : a ≤ r - 1 := max_le (by linarith) (by linarith [ht.2])
  have at' : a ≤ t := max_le ht.1 (by linarith)
  have ta : t - 1 ≤ a := le_max_right ..
  have sub : Icc a (a + 1) ⊆ Icc l r := Icc_subset_Icc al (by linarith)
  have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
  have cf : Continuous (fun u => w (p u) * F.jacobian u y) :=
    (cw.comp ((F.continuous_trajectory y).prodMk continuous_id')).mul
      ((F.continuous_jacobian hv).comp (continuous_id'.prodMk continuous_const))
  have h : (∫ u in Icc a (a + 1), w (p u) * F.jacobian u y) ≤ labelMass F w l r y :=
    setIntegral_mono_set cf.integrableOn_Icc
      (ae_of_all _ fun u => mul_nonneg ENNReal.toReal_nonneg (F.jacobian_pos u y).le)
      (Filter.Eventually.of_forall sub)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [← integral_const_mul]
  let X := wasteAt tile (d.physical (p t))
  have eq : X = ∫ _ : ℝ in Icc a (a + 1), X := by simp [Real.volume_real_Icc]
  change X ≤ _
  rw [eq]
  apply setIntegral_mono_on (continuous_const.integrableOn_Icc)
    (cf.integrableOn_Icc.const_mul _) measurableSet_Icc
  intro u hu
  have dt : |t - u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have dx : |F.position t y - F.position u y| ≤ 1 := by
    have lip := (F.lipschitz_trajectory (L := 1) (by simpa using speed) y).dist_le_mul t u
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at lip
    exact lip.trans dt
  have xw : X ≤ w (p u) := by
    unfold X w wasteAt windowDensity
    simp only [Function.comp_apply, ← d.localWaste_preimage_physical]
    apply ENNReal.toReal_mono (localWaste_ne_top _ _ _)
    apply measure_mono
    apply inter_subset_inter _ Subset.rfl
    intro q hq
    let e := Complex.equivRealProdCLM.symm
    have h : dist (e (p t)) (e (p u)) ≤ 2 := by
      rw [dist_eq_norm]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add dx dt |>.trans (by norm_num))
    exact (dist_triangle (e q) (e (p t)) (e (p u))).trans_lt
      ((add_lt_add_of_lt_of_le (show dist (e q) (e (p t)) < 10 from hq) h).trans (by norm_num))
  have n : 0 ≤ w (p u) := ENNReal.toReal_nonneg
  nlinarith [jac u (sub hu)]

end SquarePacking.WastedSpace.SharpWaste
