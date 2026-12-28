module

public import SquarePacking.WastedSpace.SharpWaste.StartRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A good half of a transverse interval

Select the starting labels by their Jacobian-weighted cost on the
whole time band. No choice depends on the second height.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {s : ℝ}

theorem half_starts (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    {w : Point → ℝ} (cw : Continuous w) (nw : ∀ p, 0 ≤ w p) {x l r N e : ℝ}
    (lr : l ≤ r) (pn : 0 < N) (pe : 0 < e)
    (total : Restart.swept F w (x - 1 / e) (x + 1 / e) l r ≤ N) :
    ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ rowSpan x (1 / e) ∧ 1 / e ≤ volume.real G ∧
      ∀ y ∈ G, labelMass F w l r y ≤ N * e := by
  let I := rowSpan x (1 / e)
  let m := labelMass F w l r
  let V := {y | N * e ≤ m y}
  have mv : MeasurableSet V :=
    (isClosed_le continuous_const (continuous_labelMass F hv cw lr)).measurableSet
  have mi : MeasurableSet I := measurableSet_Icc
  obtain ⟨ii, eq⟩ := label_mass F hv cw (x - 1 / e) (x + 1 / e) lr
  have bound := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (labelMass_nonneg F nw l r))
    ii (N * e)).trans (eq.trans_le total)
  change N * e * (volume.restrict I).real V ≤ N at bound
  rw [measureReal_restrict_apply mv, inter_comm] at bound
  have size : volume.real (I ∩ V) ≤ 1 / e := by
    apply le_of_mul_le_mul_left _ (mul_pos pn pe)
    exact bound.trans_eq (by field_simp)
  refine ⟨I \ (I ∩ V), mi.diff (mi.inter mv), sdiff_subset, ?_, ?_⟩
  · have length : volume.real I = 2 * (1 / e) := length_side _ (by positivity)
    rw [measureReal_sdiff inter_subset_left (mi.inter mv) measure_Icc_lt_top.ne, length]
    linarith
  exact fun y hy => le_of_not_ge fun h => hy.2 ⟨hy.1, h⟩

theorem slab_motion (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    {x l r M V B e : ℝ} (pe : 0 < e) (pv : 0 ≤ V)
    (room : 1 + B * V ≤ M) (anchor : s ∈ Icc l r)
    {y t : ℝ} (hy : y ∈ rowSpan x (1 / e)) (ht : t ∈ Icc l r)
    (time : |t - s| ≤ B / e ^ 2)
    (speed : ∀ u ∈ Icc l r, |v (F.sectionPath y u)| ≤ V * e) :
    F.position t y ∈ rowSpan x (M / e) := by
  have eq (u : ℝ) : sourceIntegral F u v y = F.position u y - y := by
    have c : Continuous (fun t => v (F.position t y, t)) :=
      hv.continuous.comp ((F.continuous_trajectory y).prodMk continuous_id')
    simpa only [sourceIntegral, F.initial] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => F.velocity t y) (c.intervalIntegrable (μ := volume) s u)
  have h := (source_time F hv.continuous ht anchor speed).trans
    (mul_le_mul_of_nonneg_right time (mul_nonneg pv pe.le))
  rw [eq, eq, F.initial, sub_self, sub_zero] at h
  have cmp : B / e ^ 2 * (V * e) + 1 / e ≤ M / e := by field_simp; linarith
  exact ⟨by linarith [(abs_le.mp h).1, hy.1], by linarith [(abs_le.mp h).2, hy.2]⟩

end SquarePacking.WastedSpace.SharpWaste
