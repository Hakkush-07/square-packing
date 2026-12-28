module

public import SquarePacking.WastedSpace.SharpWaste.Spans.FlowCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distortion on the displaced section

The velocity derivative is integrated only between the two
sections. Extending the time integral to the full line here
would lose control after summing over starting times.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open scoped Interval

variable {v : Point → ℝ} {u K : ℝ} (G : TransverseFlow v u)

theorem displacement {f b : ℝ → ℝ} (cb : Continuous b)
    (df : ∀ x, HasDerivAt f (b x) x) (t s : ℝ) :
    ENNReal.ofReal |f s - f t| ≤ ∫⁻ z in uIcc t s, ENNReal.ofReal |b z| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => df r)
    (cb.intervalIntegrable t s),← Real.norm_eq_abs,
    intervalIntegral.norm_integral_eq_norm_integral_uIoc,ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  simp only [Real.eNorm_eq_ofReal_abs]
  exact lintegral_mono_set uIoc_subset_uIcc

def distortion (s x : ℝ) := ENNReal.ofReal |G.jacobian s x - 1|

def density (t x : ℝ) := ENNReal.ofReal (G.jacobian t x) *
  ENNReal.ofReal |transverseDerivative v (G.position t x,t)|

theorem distortion_le (cv : ContDiff ℝ 1 v) (s x : ℝ) :
    distortion G s x ≤ ∫⁻ t in uIcc u s, density G t x := by
  have hc : Continuous (fun t =>
      transverseDerivative v (G.position t x,t) * G.jacobian t x) :=
    ((continuous_transverseDerivative cv).comp
      ((G.continuous_trajectory x).prodMk continuous_id)).mul
      ((G.continuous_jacobian cv).comp (continuous_id.prodMk (continuous_const (y := x))))
  have q := displacement hc (fun t => G.hasDerivAt_jacobian_time cv t x) u s
  rw [G.jacobian_initial] at q
  apply q.trans_eq
  apply lintegral_congr
  intro z
  dsimp only [density]
  rw [abs_mul, abs_of_pos (G.jacobian_pos z x), mul_comm,
    ENNReal.ofReal_mul (G.jacobian_pos z x).le]

set_option maxHeartbeats 600000 in
-- Fubini here compares two orders of the restricted time and label integrals.
theorem distortion_cost (cv : ContDiff ℝ 1 v) (s : ℝ) :
    (∫⁻ x, distortion G s x) ≤ ∫⁻ t in uIcc u s, lineFlux v t := by
  have mb : Measurable (Function.uncurry (density G)) :=
    (G.continuous_jacobian cv).measurable.ennreal_ofReal.mul
      (((continuous_transverseDerivative cv).comp
        (G.continuous_position.prodMk continuous_fst)).abs.measurable.ennreal_ofReal)
  have sw : Measurable (Function.uncurry (fun x t => density G t x)) := mb.comp measurable_swap
  apply (lintegral_mono (distortion_le G cv s)).trans_eq
  rw [lintegral_lintegral_swap (f := fun x t => density G t x) sw.aemeasurable]
  apply lintegral_congr
  intro t
  exact G.lintegral_section cv t (fun x => ENNReal.ofReal |transverseDerivative v (x,t)|)

theorem endpoint_cost (cv : ContDiff ℝ 1 v) (s : ℝ)
    (f : ℝ → ℝ≥0∞) (bound : ∀ x, f x ≤ ENNReal.ofReal K) :
    (∫⁻ x, f (G.position s x)) ≤ (∫⁻ x, f x) +
      ENNReal.ofReal K * ∫⁻ t in uIcc u s, lineFlux v t := by
  apply le_trans _ (add_le_add (G.lintegral_section cv s f).le
    (mul_le_mul_right (distortion_cost G cv s) (ENNReal.ofReal K)))
  have md : Measurable (distortion G s) :=
    (((G.continuous_jacobian cv).comp
      (continuous_const.prodMk continuous_id')).sub continuous_const).abs.measurable.ennreal_ofReal
  rw [← lintegral_const_mul _ md,← lintegral_add_right _
    (g := fun x => ENNReal.ofReal K * distortion G s x) (measurable_const.mul md)]
  apply lintegral_mono
  intro x
  have ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (G.jacobian s x) + distortion G s x := by
    rw [distortion,← ENNReal.ofReal_add (G.jacobian_pos s x).le (abs_nonneg _),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (G.jacobian s x - 1)])
  have b := mul_le_mul_left ge (f (G.position s x))
  rw [one_mul,add_mul] at b
  apply b.trans
  rw [mul_comm (distortion G s x)]
  exact add_le_add le_rfl (mul_le_mul_left (bound _) _)

theorem moved_cost (cv : ContDiff ℝ 1 v)
    (f : ℝ → ℝ → ℝ≥0∞) (bound : ∀ t x, f t x ≤ ENNReal.ofReal K) (h : ℝ) :
    (∫⁻ t, ∫⁻ x, f (t+h) (move G t (t+h) x)) ≤
      (∫⁻ t, ∫⁻ x, f t x) + ENNReal.ofReal K *
        (ENNReal.ofReal |h| * ∫⁻ t, lineFlux v t) := by
  have step (t : ℝ) : (∫⁻ x, f (t+h) (move G t (t+h) x)) ≤
      (∫⁻ x, f (t+h) x) + ENNReal.ofReal K * sweep volume (lineFlux v) h t :=
    endpoint_cost (rebase G t) cv (t+h) _ (bound _)
  apply (lintegral_mono step).trans
  have m := sweep_measurable (μ := volume) (flux_measurable cv) h
  rw [lintegral_add_right _ (g := fun t => ENNReal.ofReal K * sweep volume (lineFlux v) h t)
      (measurable_const.mul m),lintegral_const_mul _ m,
    sweep_integral (flux_measurable cv),lintegral_add_right_eq_self
      (fun t => ∫⁻ x, f t x) h]
end SquarePacking.WastedSpace.SharpWaste.Spans
