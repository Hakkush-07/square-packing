module

public import SquarePacking.CubePacking.Asymptotics.LocalAngularLimit
public import SquarePacking.CubePacking.Asymptotics.Staircase
public import SquarePacking.Transport.TransportFields
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Pi

/-! # A fixed test for the cubic-to-planar ratio

The kernel has mass one and is supported in the cube $[-2,2]^3$.
The same radius-six window is used in the qualitative theorem and the
remaining linear estimate. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace SquarePacking.HypercubePacking

/-- Product of three smooth, normalized one-dimensional bumps. -/
def ratioKernel (x : Point 3) : ℝ := ∏ i, saturationBump.normed volume (x i)

private theorem smooth_ratioKernel : ContDiff ℝ 1 ratioKernel := by
  apply contDiff_prod (f := fun i (x : Point 3) => saturationBump.normed volume (x i))
  intro i _
  exact saturationBump.contDiff_normed.comp (contDiff_apply ℝ _ i)

private theorem integral_ratioKernel : (∫ x, ratioKernel x) = 1 := by
  unfold ratioKernel
  rw [integral_fintype_prod_volume_eq_pow, saturationBump.integral_normed, one_pow]

private theorem support_ratioKernel : Function.support ratioKernel ⊆ Metric.closedBall 0 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  have h : x i ∈ Function.support (saturationBump.normed volume) := by
    intro hz
    exact hx (Finset.prod_eq_zero (f := fun j => saturationBump.normed volume (x j))
      (Finset.mem_univ i) hz)
  rw [saturationBump.support_normed_eq] at h
  simpa [saturationBump, Real.dist_eq] using (Metric.mem_ball.mp h).le

private theorem tsupport_ratioKernel : tsupport ratioKernel ⊆ Metric.closedBall 0 2 :=
  closure_minimal support_ratioKernel Metric.isClosed_closedBall

private theorem compact_ratioKernel : HasCompactSupport ratioKernel :=
  (isCompact_closedBall (0 : Point 3) 2).of_isClosed_subset
    (isClosed_tsupport _) tsupport_ratioKernel

/-- For this fixed kernel and window Lean proves the uniform small-waste estimate
for all packings, without any conservation assumption. -/
theorem small_ratioKernel_divergence {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s),
      0 ≤ s → ∀ x : Point 3, volume.real (P.uncovered ∩ {y | x - y ∈ Metric.ball 0 6}) < δ →
        |cubicDivergence (P.smoothedAngular ratioKernel) x| < ε :=
  small_angular_divergence_of_small_local_waste smooth_ratioKernel compact_ratioKernel
    (tsupport_ratioKernel.trans (Metric.closedBall_subset_ball (by norm_num))) hε

/-- Only the linear rate for the specified kernel and window is needed for the
ratio theorem, including its quantitative three-fifths lower exponent. -/
theorem cStar_ratio_of_linear_window
    (linear : ∃ C > (0 : ℝ), CubicLocalAngularConservation ratioKernel (Metric.ball 0 6) C) :
    Tendsto (fun k : ℕ => (cStar 3 k : ℝ) / (cStar 2 k : ℝ)) atTop atTop ∧
      ∃ b > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
        b * (k : ℝ) ^ (3 / 5 : ℝ) ≤ (cStar 3 k : ℝ) / (cStar 2 k : ℝ) := by
  obtain ⟨C, hC, bound⟩ := linear
  have radius : ∀ x ∈ Function.support ratioKernel, |x 0| ≤ 2 := by
    intro x hx
    have h := Metric.mem_closedBall.mp (support_ratioKernel hx)
    rw [dist_eq_norm, sub_zero, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h 0
  have hf : volume (Metric.ball (0 : Point 3) 6) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : Point 3) 6).measure_ne_top
      (measure_mono Metric.ball_subset_closedBall)
  have hp : 0 < volume (Metric.ball (0 : Point 3) 6) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hv := ENNReal.toReal_pos hp.ne' hf
  exact ⟨tendsto_cStar_ratio_of_local_conservation smooth_ratioKernel compact_ratioKernel
      integral_ratioKernel (by norm_num) radius Metric.isOpen_ball.measurableSet hf hv hC bound,
    cStar_ratio_three_fifths_of_local_conservation smooth_ratioKernel compact_ratioKernel
      integral_ratioKernel (by norm_num) radius Metric.isOpen_ball.measurableSet hf hv hC bound⟩

end SquarePacking.HypercubePacking
