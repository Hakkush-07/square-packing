module

public import SquarePacking.WastedSpace.SharpWaste.WindowHoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Losing the lower Jacobian bound on a material interval

Use the labels for which every Jacobian is at least a half. Their
set is closed. Elsewhere a bounded endpoint error can be absorbed
by the integrated distortion without dividing by the Jacobian.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {t₀ : ℝ}

def stableLabels (F : TransverseFlow v t₀) (a b l r : ℝ) :=
  {y | y ∈ Icc a b ∧ ∀ t ∈ Icc l r, 1 / 2 ≤ F.jacobian t y}

theorem measurable_stableLabels (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (a b l r : ℝ) : MeasurableSet (stableLabels F a b l r) := by
  have h : stableLabels F a b l r =
      Icc a b ∩ ⋂ t ∈ Icc l r, {y | 1 / 2 ≤ F.jacobian t y} := by
    ext y
    simp [stableLabels]
  rw [h]
  apply IsClosed.measurableSet
  exact isClosed_Icc.inter (isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((F.continuous_jacobian hv).comp
      (continuous_const.prodMk continuous_id')))

theorem stable_label_cost (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    {a b l r : ℝ} (anchor : t₀ ∈ Icc l r) {R : ℝ → ℝ} (nr : ∀ y, 0 ≤ R y)
    (cap : ∀ y, R y ≤ 2) {D : ℝ → ℝ≥0∞} (md : Measurable D)
    (low : ∀ y ∈ stableLabels F a b l r, ENNReal.ofReal (R y) ≤ D y) :
    ENNReal.ofReal (∫ y in Icc a b, R y) ≤
      (∫⁻ y, D y) + ENNReal.ofReal (4 * windowCost F a b l r v) := by
  by_cases ii : IntegrableOn R (Icc a b)
  · obtain ⟨J, ij, nn, mass, bound⟩ := window_distortion F hv a b anchor
    rw [ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ nr), ← mass,
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (ij.const_mul 4)
        (ae_of_all _ fun y => mul_nonneg (by norm_num) (nn y))]
    apply le_trans _ (add_le_add (setLIntegral_le_lintegral (Icc a b) D) le_rfl)
    rw [← lintegral_add_left md]
    apply setLIntegral_mono' measurableSet_Icc
    intro y hy
    by_cases h : ∀ t ∈ Icc l r, 1 / 2 ≤ F.jacobian t y
    · exact (low y ⟨hy, h⟩).trans le_self_add
    push Not at h
    obtain ⟨t, ht, small⟩ := h
    exact (ENNReal.ofReal_le_ofReal (show R y ≤ 4 * J y by
      linarith [cap y, (abs_le.mp (bound t ht y)).1])).trans le_add_self
  · rw [integral_undef ii, ENNReal.ofReal_zero]
    exact zero_le

theorem cost_from_density (F : TransverseFlow v t₀) {a b l r C : ℝ}
    (ab : a ≤ b) (lr : l ≤ r) {f w : Point → ℝ}
    (cf : ContDiff ℝ 1 f) (cw : Continuous w)
    (grad : ∀ p ∈ sweptRegion F a b l r, |transverseDerivative f p| ≤ C * w p) :
    windowCost F a b l r f ≤ C * Restart.swept F w a b l r := by
  rw [windowCost, Restart.swept, intervalIntegral.integral_of_le lr,
    ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  apply setIntegral_mono_on (continuous_section_variation F cf ab).integrableOn_Icc
    ((continuous_swept F cw ab).integrableOn_Icc.const_mul C) measurableSet_Icc
  intro t ht
  have ct : Continuous (fun y => |transverseDerivative f (y, t)|) :=
    ((continuous_transverseDerivative cf).comp (continuous_id'.prodMk continuous_const)).abs
  have ci : Continuous (fun y => w (y, t)) := cw.comp (continuous_id'.prodMk continuous_const)
  rw [← integral_const_mul]
  exact setIntegral_mono_on ct.integrableOn_Icc (ci.integrableOn_Icc.const_mul C)
    measurableSet_Icc fun x hx => grad (x, t) ⟨ht, hx⟩

end SquarePacking.WastedSpace.SharpWaste
