module

public import SquarePacking.WastedSpace.SharpWaste.SlopeFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport an affine fit between material sections

Work on a measurable set of labels and change variables only at the
last step. Charge the Jacobian defect additively, using a uniform
bound on chordal error. The formulas work in both time directions.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def sectionError (H : ℝ → ℂ) (c : ℂ) (s y : ℝ) := ‖H y - sectionPhase c s y‖

theorem sectionError_le {H : ℝ → ℂ} (nh : ∀ y, ‖H y‖ = 1) {c : ℂ} (hc : ‖c‖ = 1)
    (s y : ℝ) : sectionError H c s y ≤ 2 :=
  (norm_sub_le ..).trans_eq (by rw [nh, norm_sectionPhase, hc]; norm_num)

theorem integrableOn_sectionError_bounded {H : ℝ → ℂ} (mh : Measurable H)
    {M : ℝ} (nh : ∀ y, ‖H y‖ ≤ M) {c : ℂ} (hc : ‖c‖ = 1) (s : ℝ)
    {I : Set ℝ} (fin : volume I ≠ ⊤) : IntegrableOn (sectionError H c s) I := by
  apply (integrableOn_const (C := M + 1) fin).mono'
    (mh.sub (continuous_sectionPhase c s).measurable).norm.aestronglyMeasurable
  exact ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans (add_le_add (nh _) ((norm_sectionPhase ..).trans hc).le)

theorem integrableOn_sectionError {H : ℝ → ℂ} (mh : Measurable H)
    (nh : ∀ y, ‖H y‖ = 1) {c : ℂ} (hc : ‖c‖ = 1) (s : ℝ)
    {I : Set ℝ} (fin : volume I ≠ ⊤) : IntegrableOn (sectionError H c s) I :=
  integrableOn_sectionError_bounded mh (fun y => (nh y).le) hc s fin

/-- Absolute movement of the wall and accumulated phase need no upper bounds. -/
def drifted (c : ℂ) (s a Q : ℝ) := c * gridPhase (-(Q + s * a))

theorem norm_drifted (c : ℂ) (s a Q : ℝ) : ‖drifted c s a Q‖ = ‖c‖ := by
  rw [drifted, norm_mul, norm_gridPhase, mul_one]

def pathResidual (H K : ℝ → ℂ) (F q : ℝ → ℝ) (y : ℝ) :=
  ‖K (F y) * gridPhase (q y) - H y‖

theorem point_transport (H K : ℝ → ℂ) (F q : ℝ → ℝ)
    {c : ℂ} (hc : ‖c‖ = 1) (s a Q y : ℝ) :
    sectionError K (drifted c s a Q) s (F y) ≤
      sectionError H c s y + pathResidual H K F q y +
        2 * Real.pi * |q y - Q + s * (F y - y - a)| := by
  let u := sectionPhase (drifted c s a Q) s (F y)
  let v := sectionPhase c s y
  let t := gridPhase (q y)
  have turn : ‖v - u * t‖ ≤ 2 * Real.pi * |q y - Q + s * (F y - y - a)| := by
    unfold u v t sectionPhase drifted
    rw [mul_assoc c _ (gridPhase (F y * s)), mul_assoc c, ← gridPhase_add, ← gridPhase_add,
      ← mul_sub, norm_mul, hc, one_mul, norm_sub_rev]
    exact (norm_gridPhase_sub_le ..).trans_eq (by congr 2; ring)
  have tri := norm_sub_le_norm_sub_add_norm_sub (K (F y) * t) v (u * t)
  rw [← sub_mul, norm_mul, show ‖t‖ = 1 from norm_gridPhase _, mul_one] at tri
  apply tri.trans
  rw [add_comm (sectionError H c s y)]
  exact add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (H y) _) turn

variable {v : Point → ℝ} {t₀ : ℝ}

/-- Jacobian loss on an arbitrary measurable subset of one section. -/
theorem image_integral_loss (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (t : ℝ) {G : Set ℝ} (mg : MeasurableSet G)
    {f : ℝ → ℝ} (int : IntegrableOn f (F.position t '' G))
    {W : ℝ → ℝ} (iw : IntegrableOn W G)
    (cost : ∀ y ∈ G, F.jacobian t y * f (F.position t y) ≤ W y) :
    (∫ x in F.position t '' G, f x) ≤ ∫ y in G, W y := by
  have der (y) (_ : y ∈ G) := (F.hasDerivAt_position hv t y).hasDerivWithinAt (s := G)
  have inj := (F.bijective t).injective.injOn (s := G)
  have ii := (integrableOn_image_iff_integrableOn_abs_deriv_smul mg der inj f).mp int
  rw [integral_image_eq_integral_abs_deriv_smul mg der inj f]
  exact setIntegral_mono_on ii iw mg fun y hy => by
    rw [smul_eq_mul, abs_of_pos (F.jacobian_pos _ _)]
    exact cost y hy

/-- Propagate a fit from the anchor. The charge includes the path residual
and the absolute Jacobian error weighted by the chord bound. -/
theorem transported_fit_bounded (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (t : ℝ) {G : Set ℝ} (mg : MeasurableSet G) (fin : volume G ≠ ⊤)
    (fin' : volume (F.position t '' G) ≠ ⊤)
    {H K : ℝ → ℂ} (mh : Measurable H) {M : ℝ} (nh : ∀ y, ‖H y‖ ≤ M)
    (mk : Measurable K) (nk : ∀ y, ‖K y‖ ≤ M) {c : ℂ} (hc : ‖c‖ = 1)
    (s a Q : ℝ) (q : ℝ → ℝ) {R : ℝ → ℝ} (ir : IntegrableOn R G)
    (cost : ∀ y ∈ G, pathResidual H K (F.position t) q y +
      (M + 1) * |F.jacobian t y - 1| ≤ R y)
    {D : ℝ} (drift : ∀ y ∈ G, |q y - Q + s * (F.position t y - y - a)| ≤ D) :
    (∫ x in F.position t '' G, sectionError K (drifted c s a Q) s x) ≤
      (∫ y in G, sectionError H c s y) + (∫ y in G, R y) + volume.real G * (2 * Real.pi * D) := by
  have ii := integrableOn_sectionError_bounded mh nh hc s fin
  have h' := (norm_drifted c s a Q).trans hc
  have ji := integrableOn_sectionError_bounded mk nk h' s fin'
  have ic : IntegrableOn (fun _ => 2 * Real.pi * D) G := integrableOn_const fin
  apply le_trans (image_integral_loss F hv t mg ji ((ii.add ir).add ic) ?_)
  · rw [integral_add' (ii.add ir) ic, integral_add' ii ir, setIntegral_const, smul_eq_mul]
  intro y hy
  let W := sectionError K (drifted c s a Q) s (F.position t y)
  have nn : 0 ≤ W := norm_nonneg _
  have err : W ≤ M + 1 :=
    (norm_sub_le ..).trans (add_le_add (nk _) ((norm_sectionPhase ..).trans h').le)
  have ctrl : (F.jacobian t y - 1) * W ≤ (M + 1) * |F.jacobian t y - 1| := by
    rw [mul_comm (M + 1)]
    exact mul_le_mul (le_abs_self _) err nn (abs_nonneg _)
  simp only [Pi.add_apply]
  change F.jacobian t y * W ≤ _
  have step : W ≤ _ := point_transport H K (F.position t) q hc s a Q y
  linarith only [ctrl, step, cost y hy, mul_le_mul_of_nonneg_left (drift y hy)
    (show 0 ≤ 2 * Real.pi by positivity)]

theorem transported_fit (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (t : ℝ) {G : Set ℝ} (mg : MeasurableSet G) (fin : volume G ≠ ⊤)
    (fin' : volume (F.position t '' G) ≠ ⊤)
    {H K : ℝ → ℂ} (mh : Measurable H) (nh : ∀ y, ‖H y‖ = 1)
    (mk : Measurable K) (nk : ∀ y, ‖K y‖ = 1) {c : ℂ} (hc : ‖c‖ = 1)
    (s a Q : ℝ) (q : ℝ → ℝ) {R : ℝ → ℝ} (ir : IntegrableOn R G)
    (cost : ∀ y ∈ G, pathResidual H K (F.position t) q y +
      2 * |F.jacobian t y - 1| ≤ R y)
    {D : ℝ} (drift : ∀ y ∈ G, |q y - Q + s * (F.position t y - y - a)| ≤ D) :
    (∫ x in F.position t '' G, sectionError K (drifted c s a Q) s x) ≤
      (∫ y in G, sectionError H c s y) + (∫ y in G, R y) + volume.real G * (2 * Real.pi * D) :=
  transported_fit_bounded F hv t mg fin fin' mh (fun y => (nh y).le) mk (fun y => (nk y).le)
    hc s a Q q ir (by simpa only [one_add_one_eq_two] using cost) drift

end SquarePacking.WastedSpace.SharpWaste
