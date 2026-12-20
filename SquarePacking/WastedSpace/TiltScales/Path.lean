module

public import SquarePacking.WastedSpace.OrientationThreshold.Field
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Phase deviation along a weighted trajectory

Differentiate χ(exp(2πiP) − 1) along a trajectory. This charges the rate
only where χ is positive, even if the trajectory previously met a large tilt.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TiltScales

open TransverseFlow OrientationThreshold

variable {v g χ : Point → ℝ} {s : ℝ} (F : TransverseFlow v s)

private theorem path_estimate (cv : Continuous v) (vel : ∀ z, |v z| ≤ 1)
    (cg : Continuous g) (cc : ContDiff ℝ 1 χ) (nn : ∀ z, 0 ≤ χ z) (p : Point) :
    ENNReal.ofReal (χ p * ‖gridPhase (F.predictedLift g p) - 1‖) ≤
      8 * ∫⁻ t, ENNReal.ofReal (‖fderiv ℝ χ (F.position t (F.label p),t)‖ +
        χ (F.position t (F.label p),t) * |g (F.position t (F.label p),t)|) := by
  let l := F.label p
  let z := fun t => (F.position t l,t)
  let u := fun t => F.rateIntegral g t l
  let D := fun t => fderiv ℝ χ (z t) (v (z t),1)
  let f := fun t => (χ (z t) : ℂ) * (gridPhase (u t) - 1)
  let d := fun t => (D t : ℂ) * (gridPhase (u t) - 1) + (χ (z t) : ℂ) *
    (gridPhase (u t) * ((2 * Real.pi * g (z t) : ℝ) * Complex.I))
  have cz : Continuous z := (F.continuous_trajectory l).prodMk continuous_id
  have du (t) : HasDerivAt u (g (z t)) t := F.hasDerivAt_rateIntegral_time cg t l
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have cD : Continuous D := ((cc.continuous_fderiv one_ne_zero).comp cz).clm_apply
    ((cv.comp cz).prodMk continuous_const)
  have cd : Continuous d := by
    have h := Complex.continuous_ofReal
    exact ((h.comp cD).mul ((continuous_gridPhase.comp cu).sub continuous_const)).add
      ((h.comp (cc.continuous.comp cz)).mul ((continuous_gridPhase.comp cu).mul
        ((h.comp (continuous_const.mul (cg.comp cz))).mul continuous_const)))
  have df (t) : HasDerivAt f (d t) t := by
    have dz : HasDerivAt z (v (z t),1) t :=
      HasDerivAt.prodMk (F.velocity t l) (hasDerivAt_id' _)
    have dc : HasDerivAt (χ ∘ z) (D t) t :=
      (cc.differentiable_one (z t)).hasFDerivAt.comp_hasDerivAt t dz
    exact dc.ofReal_comp.mul ((hasDerivAt_gridPhase (du t)).sub_const _)
  have pt (t) : ‖d t‖ ≤ 8 * (‖fderiv ℝ χ (z t)‖ + χ (z t) * |g (z t)|) := by
    have b : |D t| ≤ ‖fderiv ℝ χ (z t)‖ := by
      have le := (fderiv ℝ χ (z t)).le_opNorm (v (z t),1)
      rw [Real.norm_eq_abs,Prod.norm_def,Real.norm_eq_abs,norm_one,max_eq_right (vel _),
        mul_one] at le
      exact le
    apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_gridPhase,Complex.norm_I,
      mul_one,one_mul,abs_of_nonneg (nn _),abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul b (one_dist (norm_gridPhase (u t))) (norm_nonneg _)
      (norm_nonneg _),norm_nonneg (fderiv ℝ χ (z t)),mul_le_mul_of_nonneg_right
        Real.pi_lt_four.le (mul_nonneg (nn (z t)) (abs_nonneg (g (z t))))]
  have eq : f s = 0 := by simp [f,u,rateIntegral,gridPhase_zero]
  have ep : f p.2 = (χ p : ℂ) * (gridPhase (F.predictedLift g p) - 1) := by
    simp only [f,z,l,F.position_label,Prod.mk.eta]; rfl
  have b : ENNReal.ofReal ‖f p.2 - f s‖ ≤ ∫⁻ t, ‖d t‖ₑ := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => df t)
      (cd.intervalIntegrable s p.2),intervalIntegral.norm_integral_eq_norm_integral_uIoc,
      ofReal_norm]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)
  rw [eq,sub_zero,ep,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn p)] at b
  apply b.trans
  rw [← lintegral_const_mul' _ _ (by norm_num : (8:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono
  intro t
  dsimp only
  rw [← ofReal_norm,← ENNReal.ofReal_ofNat (n := 8),← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (pt t)

/-- Control the weighted deviation on every trajectory. Bad Jacobians cost
only the transverse variation of the velocity. -/
theorem gated_paths (cv : ContDiff ℝ 1 v) (vel : ∀ z, |v z| ≤ 1)
    (cg : Continuous g) (cc : ContDiff ℝ 1 χ) (unit : ∀ z, χ z ∈ Icc 0 1)
    {J G Q : ℝ} (hj : 0 ≤ J) (hg : 0 ≤ G) (hq : 0 ≤ Q)
    (var : (∫⁻ p, ENNReal.ofReal |transverseDerivative v p|) ≤ ENNReal.ofReal J)
    (grad : (∫⁻ p, ‖fderiv ℝ χ p‖ₑ) ≤ ENNReal.ofReal G)
    (rate : (∫⁻ p, ENNReal.ofReal (χ p * |g p|)) ≤ ENNReal.ofReal Q) :
    Controls F (fun p => χ p * ‖gridPhase (F.predictedLift g p) - 1‖)
      (6*J+32*(G+Q)) := by
  let D := fun p => ENNReal.ofReal |transverseDerivative v p|
  let U := F.lowCostLabels D (1/2)
  have md : Measurable D := (continuous_transverseDerivative cv).abs.measurable.ennreal_ofReal
  have mu : MeasurableSet U := F.measurableSet_lowCostLabels cv md _
  have bad : volume Uᶜ ≤ ENNReal.ofReal (2*J) := by
    apply (F.volume_compl_lowCostLabels_le cv md (by norm_num : (0:ℝ) < 1/2)).trans
    apply (ENNReal.div_le_div_right var _).trans_eq
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    norm_num [div_eq_mul_inv,mul_comm]
  let w := fun p => ENNReal.ofReal (‖fderiv ℝ χ p‖ + χ p * |g p|)
  have mc := (cc.continuous_fderiv one_ne_zero).norm
  have mw : Measurable w :=
    (mc.add (cc.continuous.mul cg.abs)).measurable.ennreal_ofReal
  have iw : (∫⁻ p, w p) ≤ ENNReal.ofReal (G+Q) := by
    simp only [w,ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg (unit _).1 (abs_nonneg _)),
      ofReal_norm]
    rw [lintegral_add_left (cc.continuous_fderiv one_ne_zero).measurable.eNorm,
      ENNReal.ofReal_add hg hq]
    exact add_le_add grad rate
  rw [show 6*J = 2*(2*J+J) by ring]
  apply controls_of_paths F cv mu.compl bad (by positivity) hj (by positivity) var mw iw
  · exact fun z => (mul_le_of_le_one_left (norm_nonneg _) (unit z).2).trans
      (one_dist (norm_gridPhase _))
  · intro l out t
    have hl : l ∈ U := not_not.mp out
    exact F.jacobian_bounds_of_weightedCost cv (C := 1) zero_le_one
      (by norm_num : (1:ℝ) * (1/2) ≤ 1/2) (fun p => by simp [D]) (le_of_lt hl) t
  · exact fun z _ => path_estimate F cv.continuous vel cg cc (fun p => (unit p).1) z

end SquarePacking.WastedSpace.TiltScales
