module

public import SquarePacking.SquareCovering.Sharp.Oscillation
import all SquarePacking.WastedSpace.SharpWaste.ComponentGradient

/-! # Local derivatives of the smoothed angular data -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste


variable {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ} {f : Point → ℝ}
  {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

def kernelVariation := ∫ x, ‖fderiv ℝ angleKernel x‖

theorem variation_nonneg : 0 ≤ kernelVariation := integral_nonneg fun _ => norm_nonneg _

/-- Subtracting a constant on the support of the kernel removes any
dependence on its value at a chosen tile. -/
theorem convolution_derivative {g : Point → ℝ} {B r b : ℝ} (mg : Measurable g)
    (ig : LocallyIntegrable g volume) (bound : ∀ x, |g x| ≤ B)
    (hr : 0 ≤ r) (near : ∀ x ∈ disk p 4, |g x - b| ≤ r) :
    ‖fderiv ℝ (convolution g angleKernel (ContinuousLinearMap.mul ℝ ℝ) volume) p‖ ≤
      kernelVariation * r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg variation_nonneg hr)
  intro v hv
  let k (x : Point) := fderiv ℝ angleKernel (p - x) v
  have major (x : Point) : |k x| ≤ ‖fderiv ℝ angleKernel (p - x)‖ := by
    simpa only [k, hv, mul_one, Real.norm_eq_abs] using (fderiv ℝ angleKernel (p - x)).le_opNorm v
  have hk : Continuous k :=
    (continuous_kernelDerivative.comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const
  have shift := integrable_shifted_kernelDerivative p
  have ik : Integrable k := shift.mono' hk.aestronglyMeasurable (ae_of_all _ major)
  have iw : Integrable fun x => k x * g x :=
    ik.mul_bdd mg.aestronglyMeasurable
      (ae_of_all _ bound)
  have eq : fderiv ℝ (convolution g angleKernel (ContinuousLinearMap.mul ℝ ℝ) volume) p v =
      ∫ x, k x * (g x - b) := by
    simp_rw [mul_sub]
    rw [integral_sub iw (ik.mul_const _), integral_mul_const,
      show (∫ x, k x) = 0 from integral_angleKernel_fderiv_sub p v, zero_mul, sub_zero]
    exact fderiv_convolution_apply _ ig p v
  rw [eq]
  apply (norm_integral_le_of_norm_le (shift.mul_const r) ?_).trans
  · rw [integral_mul_const, kernelVariation, Measure.volume_eq_prod,
      integral_sub_left_eq_self (fun x => ‖fderiv ℝ angleKernel x‖) _ p]
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    by_cases e : k x = 0
    · rw [e, abs_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) hr
    exact mul_le_mul (major x)
      (near x (disk_mono p (by norm_num) (support_directional_kernel p v e)))
      (abs_nonneg _) (norm_nonneg _)

theorem average_derivative {a : UnitSquare → ℝ} {B r b : ℝ} (bound : ∀ q, |a q| ≤ B)
    (hr : 0 ≤ r) (near : ∀ x ∈ disk p 4, |raw t L a x - b| ≤ r) :
    ‖fderiv ℝ (average t L a) p‖ ≤ kernelVariation * r :=
  convolution_derivative (raw_measurable ..) (raw_local t L bound)
    (fun x => bound (representative t L x)) hr near

theorem component_derivative (c : Covers t (rect L L)) (hl : 0 ≤ L) (h : Control t L f)
    {a : UnitSquare → ℝ} {B K : ℝ} (bound : ∀ q, |a q| ≤ B) (hk : 0 ≤ K)
    (lip : ∀ q r, |a q - a r| ≤ K * orientationDist q.angle r.angle) (p : Point) :
    ‖fderiv ℝ (average t L a) p‖ ≤ kernelVariation * (K * f p) := by
  obtain ⟨i, hi, _⟩ := c.label hl p
  exact average_derivative (b := a (complete t L i)) bound (mul_nonneg hk (h.nonneg _))
    fun x hx => (lip _ _).trans
      (mul_le_mul_of_nonneg_left (close_owner c hl h (incident_near hi) hx) hk)

theorem gradients (c : Covers t (rect L L)) (hl : 0 ≤ L) (h : Control t L f)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (p : Point) :
    ‖fderiv ℝ (average t L (signedCap δ)) p‖ ≤ kernelVariation * (9 * f p) ∧
    ‖fderiv ℝ (average t L (crossCap δ)) p‖ ≤ kernelVariation * (9 * f p) ∧
    ‖fderiv ℝ (speed t L δ) p‖ ≤ kernelVariation * (40 * f p) :=
  ⟨component_derivative c hl h (abs_signedCap_le hp.le) (by norm_num)
      (fun q r => (cap_components_le hp hs q r).1) p,
    component_derivative c hl h (cross_bound hp hs) (by norm_num)
      (fun q r => (cap_components_le hp hs q r).2) p,
    component_derivative c hl h (abs_slopeWeight_le hp) (by norm_num)
      (slopeWeight_lipschitz hp hs) p⟩

end SquarePacking.SquareCovering.Sharp
