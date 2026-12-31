module

public import SquarePacking.SquareCovering.Profile.Levels
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Second derivatives of the averaging kernel -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

variable {m : ℕ} {b : Point → ℝ} {V : ℝ}

def D (v : Point) (u : Point → ℝ) (p : Point) := fderiv ℝ u p v

theorem smooth_two (hm : 0 < (m : ℝ)) (hi : LocallyIntegrable b) :
    ContDiff ℝ 2 (smooth .vertical m b) :=
  (profile_compact .vertical hm).contDiff_convolution_right
    (n := 2) (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip hi (profile_smooth_two ..)

theorem diff_D (h : ContDiff ℝ 2 b) (v : Point) : ContDiff ℝ 1 (D v b) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem grad_diff (m : ℕ) (v : Point) :
    ContDiff ℝ 1 (gradient .vertical m v) :=
  diff_D (profile_smooth_two ..) v

def hess (m : ℕ) (v w : Point) := D w (gradient .vertical m v)

private theorem hess_eq (hm : 0 < (m : ℝ)) (hi : LocallyIntegrable b) (v w : Point) :
    D w (D v (smooth .vertical m b)) = act (hess m v w) b := by
  have e : D v (smooth .vertical m b) =
      convolution b (gradient .vertical m v)
        (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip volume := by
    funext p
    rw [D, smooth_deriv .vertical hm hi, act_eq]
    rfl
  let op := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip
  have sk := grad_compact .vertical hm v
  have ck := grad_diff m v
  funext z
  rw [e, D, (sk.hasFDerivAt_convolution_right op hi ck z).fderiv, act_eq]
  exact convolution_precompR_apply _ hi (sk.fderiv ℝ) (ck.continuous_fderiv one_ne_zero) z w

private theorem hess_scale (m : ℕ) (v w : Point) :
    hess m v w = rescaleField ((m : ℝ)⁻¹ ^ 4) ((m : ℝ)⁻¹) (hess 1 v w) := by
  let r := (m : ℝ)⁻¹
  have diff := (grad_diff 1 v).differentiable one_ne_zero
  funext p
  have h := (((diff (r • p)).hasFDerivAt.comp p
    ((hasFDerivAt_id p).const_smul r)).const_smul (r ^ 3))
  have e : fderiv ℝ (gradient .vertical m v) p =
      r ^ 3 • (fderiv ℝ (gradient .vertical 1 v) (r • p)).comp (r • (1 : Point →L[ℝ] Point)) := by
    rw [grad_scale]
    exact h.fderiv
  unfold hess D rescaleField
  rw [e]
  simp [r]
  ring

def mass (v w : Point) := ∫ p, ‖hess 1 v w p‖

private theorem hess_tap (hm : 0 < (m : ℝ)) (v w : Point) :
    Tap (hess m v w) m (mass v w / (m : ℝ)^2) := by
  have ct : Continuous (hess m v w) :=
    ((grad_diff m v).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sk : HasCompactSupport (hess m v w) :=
    ((grad_compact .vertical hm v).fderiv ℝ).comp_left
      (g := fun A : Point →L[ℝ] ℝ => A w) (by simp)
  refine ⟨ct, ?_, ct.integrable_of_hasCompactSupport sk, ?_⟩
  · intro p hp
    by_contra! h
    have e : Current.profile .vertical m =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with z hz
      exact by_contra fun b => (not_le.mpr hz) ((profile_tap .vertical hm).radius z b)
    have eg : gradient .vertical m v =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [e.eventuallyEq_nhds] with z hz
      rw [gradient, hz.fderiv_eq, fderiv_fun_const]
      rfl
    apply hp
    rw [hess, D, eg.fderiv_eq, fderiv_fun_const]
    rfl
  · rw [hess_scale]
    have e (p : Point) : ‖rescaleField ((m : ℝ)⁻¹ ^ 4) (m : ℝ)⁻¹ (hess 1 v w) p‖ =
        rescaleField ((m : ℝ)⁻¹ ^ 4) (m : ℝ)⁻¹ (fun p => ‖hess 1 v w p‖) p := by
      rw [rescaleField, norm_mul, Real.norm_of_nonneg (by positivity)]
      rfl
    simp_rw [e]
    rw [integral_rescaleField _ (by positivity)]
    exact le_of_eq (by unfold mass; field_simp)

theorem hess_bounds (hm : 0 < (m : ℝ)) (move : Moves b V) (pos : 0 ≤ V)
    (mb : Measurable b) (bb : ∀ p, ‖b p‖ ≤ 1) (v w : Point) :
    let H := D w (D v (smooth .vertical m b))
    Cost H (mass v w / (m : ℝ)^2 * (m * V)) ∧ ∀ p, ‖H p‖ ≤ mass v w / (m : ℝ)^2 := by
  rw [hess_eq hm (local_of_bound mb bb)]
  have hg := hess_tap hm v w
  have zero : act (hess m v w) (fun _ => (1 : ℝ)) = fun _ => 0 := by
    rw [← hess_eq hm continuous_const.locallyIntegrable]
    have e : smooth .vertical m (fun _ => (1 : ℝ)) = fun _ => 1 :=
      funext fun _ => smooth_constant .vertical hm fun _ _ => rfl
    funext p
    unfold D
    simp [e]
  refine ⟨?_, fun p => (hg.act_le bb zero_le_one p).trans (by simp)⟩
  have e := hg.exchange hm move mb bb pos (u := fun _ => (1 : ℝ))
    measurable_const (fun _ => (norm_one : ‖(1 : ℝ)‖ = 1).le)
  simpa only [zero, smul_eq_mul, mul_one, mul_zero, sub_zero] using e

end SquarePacking.SquareCovering.Profile
