module

public import SquarePacking.WastedSpace.SharpWaste.Spans.SafeMarginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transporting a window about a safe center

The integrated entry cost controls the Jacobian error on the whole
window. Only its center needs the neighborhood test. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPhase

open WastedSpace.SharpWaste

open Spans

variable {ι : Type} {tile : ι → UnitSquare} {δ l r t y z h B H : ℝ}
    {d : TransportDirection} {v : Point → ℝ} {D : ℝ → ℝ} {F : TransverseFlow v l}

theorem span_volume (z h : ℝ) :
    volume (rowSpan z h) = ENNReal.ofReal (2 * h) := by
  rw [rowSpan, Real.volume_Icc, show z + h - (z - h) = 2 * h by ring]

private theorem enlarge (f : ℝ → ℝ) (bound : ∀ x, f x ≤ 2) (z : ℝ)
    (nh : 0 ≤ h) (nb : 0 ≤ B) :
    (∫⁻ x in rowSpan z (h + 2 * B), ENNReal.ofReal (f x)) ≤
      (∫⁻ x in rowSpan z h, ENNReal.ofReal (f x)) + ENNReal.ofReal (8 * B) := by
  let I := rowSpan z h
  let J := rowSpan z (h + 2 * B)
  have m : MeasurableSet I := measurableSet_Icc
  have sub : I ⊆ J := Icc_subset_Icc (by linarith : z - (h + 2 * B) ≤ z - h) (by linarith)
  rw [← lintegral_add_compl (μ := volume.restrict J) _ m,
    Measure.restrict_restrict m, inter_eq_left.mpr sub, Measure.restrict_restrict m.compl,
    inter_comm Iᶜ, ← sdiff_eq]
  refine add_le_add le_rfl ((lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (bound x))).trans ?_)
  rw [setLIntegral_const, measure_sdiff sub m.nullMeasurableSet (by
    unfold I; rw [span_volume _ h]; finiteness)]
  unfold J I
  rw [span_volume _ (h + 2 * B), span_volume _ h,
    ← ENNReal.ofReal_sub _ (by positivity : 0 ≤ 2 * h),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- Pull a bounded nonnegative error back to the first section. Allow
4B for the two changes of density and 8B for the two ends. -/
theorem window_transport (budget : EntryBudget tile δ d F r D)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc l r) (ht : t ∈ Icc l r)
    (ph : 0 < h) (nb : 0 ≤ B) (small : B ≤ h) (safe : Safe F D y h H B z)
    (f : ℝ → ℝ) (nn : ∀ x, 0 ≤ f x) (bound : ∀ x, f x ≤ 2) :
    (∫⁻ x in rowSpan z h, ENNReal.ofReal (f (move F y t x))) ≤
    (∫⁻ x in rowSpan (move F y t z) h, ENNReal.ofReal (f x)) + ENNReal.ofReal (12 * B) := by
  let a := F.label (z,y)
  let I := rowSpan z h
  let J := rowSpan (move F y t z) (h + 2 * B)
  let U := rowSpan a (2 * h)
  have m : MeasurableSet U := measurableSet_Icc
  have cost : (∫ x in U, D x) ≤ B := safe.2
  have sub : I ⊆ F.position y '' U := budget.covers hv hy (by positivity) (by
    rw [show F.position y a = z from F.position_label (z,y), sub_self, abs_zero]
    change 0 + h + (∫ x in U, D x) ≤ _
    linarith)
  have pay : (∫⁻ x in U, ENNReal.ofReal (4 * D x)) ≤ ENNReal.ofReal (4 * B) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (budget.integrable.integrableOn.const_mul 4)
      (ae_of_all _ fun x => mul_nonneg (by norm_num) (budget.nonneg x)), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine le_trans (b := (∫⁻ x in J, ENNReal.ofReal (f x)) +
    (∫⁻ x in U, ENNReal.ofReal (4 * D x))) ?_ ?_
  · rw [← lintegral_indicator (show MeasurableSet I from measurableSet_Icc),
      ← lintegral_indicator (show MeasurableSet J from measurableSet_Icc),
      ← lintegral_indicator m, ← F.lintegral_section hv y,
      ← F.lintegral_section hv t (J.indicator (fun x => ENNReal.ofReal (f x))),
      ← lintegral_add_right _ (((budget.measurable.const_mul 4).ennreal_ofReal).indicator m)]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : F.position y x ∈ I
    · obtain ⟨w, hw, eq⟩ := sub hx
      have hu : x ∈ U := (F.bijective y).injective eq ▸ hw
      have near : |F.position y x - z| ≤ h := abs_le.mpr
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have step := entry_spacing budget hv hy ph small safe near t ht
      have moved : move F y t (F.position y x) = F.position t x := by rw [move, F.label_position]
      rw [moved] at step
      have hj : F.position t x ∈ J := by
        rw [abs_le] at step near
        exact ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hx, indicator_of_mem hj, indicator_of_mem hu, moved,
        ← ENNReal.ofReal_mul (F.jacobian_pos _ _).le,
        ← ENNReal.ofReal_mul (F.jacobian_pos _ _).le,
        ← ENNReal.ofReal_add (mul_nonneg (F.jacobian_pos _ _).le (nn _))
          (mul_nonneg (by norm_num) (budget.nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      have dj : F.jacobian y x - F.jacobian t x ≤ 2 * D x := by
        linarith [(abs_le.mp (budget.jac x y hy)).2, (abs_le.mp (budget.jac x t ht)).1]
      linarith only [mul_le_mul dj (bound (F.position t x)) (nn _) (by
        exact mul_nonneg (by norm_num) (budget.nonneg _))]
    rw [indicator_of_notMem hx, mul_zero]
    exact zero_le
  refine (add_le_add (enlarge f bound _ ph.le nb) pay).trans_eq ?_
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
    show 8 * B + 4 * B = 12 * B by ring]

end SquarePacking.Deficiency.WallPhase
