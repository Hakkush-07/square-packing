module

public import SquarePacking.SquareCovering.Rigidity.Current.Exchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First derivatives of the section kernel -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

open Fourier

variable {m : ℕ}

theorem grad_continuous (d : TransportDirection) (m : ℕ) (v : Point) :
    Continuous (gradient d m v) :=
  ((profile_smooth d m).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem grad_compact (d : TransportDirection) (hm : 0 < (m : ℝ)) (v : Point) :
    HasCompactSupport (gradient d m v) :=
  ((profile_compact d hm).fderiv ℝ).comp_left (g := fun A : Point →L[ℝ] ℝ => A v) (by simp)

theorem grad_scale (d : TransportDirection) (m : ℕ) (v : Point) :
    gradient d m v = rescaleField ((m : ℝ)⁻¹ ^ 3) ((m : ℝ)⁻¹) (gradient d 1 v) := by
  let r := (m : ℝ)⁻¹
  have eq : profile d m = fun p => r ^ 2 * profile d 1 (r • p) := by
    funext p
    simp [profile, kernel, rescaleField, r]
  have diff := (profile_smooth d 1).differentiable one_ne_zero
  funext p
  have h := (((diff (r • p)).hasFDerivAt.comp p
    ((hasFDerivAt_id p).const_smul r)).const_smul (r ^ 2))
  have e : fderiv ℝ (profile d m) p =
      r ^ 2 • (fderiv ℝ (profile d 1) (r • p)).comp (r • (1 : Point →L[ℝ] Point)) := by
    rw [eq]
    exact h.fderiv
  unfold gradient rescaleField
  rw [e]
  simp [r]
  ring

private def mass (d : TransportDirection) (v : Point) := ∫ p, ‖gradient d 1 v p‖

private theorem grad_tap (d : TransportDirection) (hm : 0 < (m : ℝ)) (v : Point)
    {A : ℝ} (ha : mass d v ≤ A) : Tap (gradient d m v) m (A / m) := by
  have ct := grad_continuous d m v
  refine ⟨ct, ?_, ct.integrable_of_hasCompactSupport (grad_compact d hm v), ?_⟩
  · intro p hp
    by_contra! h
    have e : profile d m =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with z hz
      exact by_contra fun b => (not_le.mpr hz) ((profile_tap d hm).radius z b)
    apply hp
    rw [gradient, e.fderiv_eq, fderiv_fun_const]
    rfl
  · rw [grad_scale]
    have e (p : Point) : ‖rescaleField ((m : ℝ)⁻¹ ^ 3) (m : ℝ)⁻¹ (gradient d 1 v) p‖ =
        rescaleField ((m : ℝ)⁻¹ ^ 3) (m : ℝ)⁻¹ (fun p => ‖gradient d 1 v p‖) p := by
      rw [rescaleField, norm_mul, Real.norm_of_nonneg (by positivity)]
      rfl
    simp_rw [e]
    rw [integral_rescaleField _ (by positivity)]
    exact le_trans (le_of_eq (show _ = mass d v / m by unfold mass; field_simp))
      (div_le_div_of_nonneg_right ha hm.le)

theorem gradient_bounds :
    ∃ A > (0 : ℝ), ∀ (d : TransportDirection) {m : ℕ}, 0 < (m : ℝ) →
      Tap (gradient d m (1, 0)) m (A / m) ∧ Tap (gradient d m (0, 1)) m (A / m) := by
  let a (d : TransportDirection) := max (mass d (1, 0)) (mass d (0, 1))
  let A := max 1 (max (a .horizontal) (a .vertical))
  have le (d : TransportDirection) : a d ≤ A := by
    cases d <;> unfold A <;> simp
  exact ⟨A, zero_lt_one.trans_le (le_max_left ..), fun d _ hm =>
    ⟨grad_tap d hm _ ((le_max_left ..).trans (le d)),
     grad_tap d hm _ ((le_max_right ..).trans (le d))⟩⟩

theorem gradient_const (d : TransportDirection) (hm : 0 < (m : ℝ))
    (p v : Point) : act (gradient d m v) (fun _ => (1 : ℝ)) p = 0 := by
  have e : smooth d m (fun _ => (1 : ℝ)) = fun _ => 1 :=
    funext fun _ => smooth_constant d hm fun _ _ => rfl
  rw [← smooth_deriv d hm (continuous_const.locallyIntegrable), e, fderiv_fun_const]
  rfl

end Current

end Rigidity

end SquarePacking.SquareCovering
