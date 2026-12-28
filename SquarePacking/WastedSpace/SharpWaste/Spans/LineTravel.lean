module

public import SquarePacking.WastedSpace.SharpWaste.Spans.SelectLine
public import SquarePacking.WastedSpace.SharpWaste.Spans.Sweep
public import SquarePacking.WastedSpace.SharpWaste.Spans.Masks
public import SquarePacking.WastedSpace.SharpWaste.Spans.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stable signs over a whole travel interval

Count all bad starting heights by integrating the variation on a
sliding interval. A good height works simultaneously for both signs.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open scoped Interval

variable {f w : ℝ → ℝ} {B L h D : ℝ}

theorem RegularLine.stable (r : RegularLine f w B L) (p : 0 < h) (nd : 0 ≤ D) :
    ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (8 * D * B / h) ∧
      ∀ t ∉ X, ∀ z, |z - t| ≤ D → |f z - f t| ≤ h / 4 := by
  let v := fun t => ENNReal.ofReal (w t)
  have mv : Measurable v := r.rate.measurable.ennreal_ofReal
  let A := fun t => sweep volume v (2 * D) (t + -D)
  have ma : Measurable A := (sweep_measurable mv _).comp (measurable_id.add_const _)
  have b : (∫⁻ t, A t) ≤ ENNReal.ofReal (8 * D * B / h * (h / 4)) := by
    unfold A
    rw [lintegral_add_right_eq_self,sweep_integral mv,abs_of_nonneg (by positivity),
      show 8 * D * B / h * (h / 4) = 2 * D * B by field_simp; ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * D)]
    unfold v
    rw [← ofReal_integral_eq_lintegral_ofReal r.int (ae_of_all _ r.nn)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal r.bound) _
  obtain ⟨X,mx,vx,out⟩ := width_markov ma (by positivity) b
  refine ⟨X,mx,vx,?_⟩
  intro t ht z near
  apply (r.step z t).trans
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ h / 4)).mp
  rw [ofReal_integral_eq_lintegral_ofReal r.int.integrableOn (ae_of_all _ r.nn)]
  refine le_trans (lintegral_mono_set ?_) (out t ht)
  have hzt := abs_le.mp near
  rw [uIcc_of_le (show t + -D ≤ t + -D + 2 * D by linarith)]
  exact Icc_subset_Icc (le_min (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

theorem sign_plateau (p : 0 < h) {t z : ℝ} (large : h ≤ |f t|)
    (step : |f z - f t| ≤ h / 4) :
    (0 ≤ f t ∧ mask h f z = 1) ∨ (f t < 0 ∧ mask h (-f) z = 1) := by
  rcases le_or_gt 0 (f t) with a | a
  · rw [abs_of_nonneg a] at large
    exact .inl ⟨a,mask_plateau p large step⟩
  rw [abs_of_neg a] at large
  exact .inr ⟨a,mask_plateau (f := -f) (x := t) p large
    (by simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (f t)] using step)⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
