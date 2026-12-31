module

public import SquarePacking.SquareCovering.Rigidity.PhaseLoss
public import SquarePacking.Transport.RescaledFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed smooth probability kernel for the two phase tests -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Fourier
open scoped ContDiff

/-- Rescale the same radial kernel used for packing, leaving room
between its support and the edge of the test window. -/
def base : Point → ℝ := rescaleField 64 8 orientationKernel

theorem base_smooth : ContDiff ℝ ∞ base :=
  contDiff_const.mul (contDiff_orientationKernel.comp (contDiff_id.const_smul _))

theorem base_compact : HasCompactSupport base :=
  hasCompactSupport_rescaleField _ (by norm_num) hasCompactSupport_orientationKernel

theorem base_mass : (∫ p, base p) = 1 := by
  rw [base, integral_rescaleField _ (by norm_num), integral_orientationKernel]
  norm_num

theorem base_nonneg (p : Point) : 0 ≤ base p :=
  mul_nonneg (by norm_num) (orientationKernel_nonneg _)

theorem base_radius {p : Point} (e : base p ≠ 0) : ‖p‖ ≤ 1 / 2 := by
  have b : orientationKernel ((8 : ℝ) • p) ≠ 0 :=
    fun eq => e (by simp [base, rescaleField, eq])
  have d : Complex.measurableEquivRealProd.symm ((8 : ℝ) • p) ∈
      Metric.ball (0 : ℂ) orientationBump.rOut := by
    rw [← orientationBump.support_normed_eq (μ := volume)]
    exact b
  let z := Complex.measurableEquivRealProd.symm ((8 : ℝ) • p)
  have l : ‖z‖ < 3 := by
    rw [Metric.mem_ball, dist_zero_right] at d
    exact d
  have k : ‖(8 : ℝ) • p‖ ≤ ‖z‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at k
  linarith only [k, l]

def kernel (m : ℕ) (z : Point) (p : Point) :=
  rescaleField ((m : ℝ)⁻¹ ^ 2) (m : ℝ)⁻¹ base (p - z)

theorem kernel_continuous (m : ℕ) : Continuous (Function.uncurry (kernel m)) := by
  have v : Continuous (fun a : Point × Point => (m : ℝ)⁻¹ • (a.2 - a.1)) := by fun_prop
  exact continuous_const.mul (base_smooth.continuous.comp v)

theorem kernel_nonneg (m : ℕ) (z p : Point) : 0 ≤ kernel m z p :=
  mul_nonneg (sq_nonneg _) (base_nonneg _)

theorem kernel_mass {m : ℕ} (hm : 0 < (m : ℝ)) (z : Point) :
    (∫ p, kernel m z p) = 1 := by
  unfold kernel
  rw [Measure.volume_eq_prod, integral_sub_right_eq_self, ← Measure.volume_eq_prod,
    integral_rescaleField _ (by positivity), base_mass, div_self (by positivity), mul_one]

theorem kernel_integrable {m : ℕ} (hm : 0 < (m : ℝ)) (z : Point) :
    Integrable (kernel m z) := by
  have v : Continuous (fun p : Point => (m : ℝ)⁻¹ • p) := by fun_prop
  have ct : Continuous (rescaleField ((m : ℝ)⁻¹ ^ 2) (m : ℝ)⁻¹ base) :=
    continuous_const.mul (base_smooth.continuous.comp v)
  have hi := ct.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_rescaleField _ (by positivity) base_compact)
  rw [Measure.volume_eq_prod] at hi ⊢
  exact hi.comp_sub_right z

theorem kernel_support {m : ℕ} (hm : 0 < (m : ℝ)) (z : Point) :
    tsupport (fun p => (kernel m z p : ℂ)) ⊆ Metric.closedBall z ((m : ℝ) / 2) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  have b : base ((m : ℝ)⁻¹ • (p - z)) ≠ 0 := fun e =>
    hp (by simp [kernel, rescaleField, e])
  have k := base_radius b
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hm] at k
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith only [k]

end Rigidity

end SquarePacking.SquareCovering
