module

public import SquarePacking.Deficiency.WallShift.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed shift from local deviations

Use the same unit constant for both terms on one window, then take the
infimum. There is no measurability requirement on a choice of constants. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallShift

open WastedSpace.SharpWaste

def deviation (Z : ℝ → ℂ) (r t : ℝ) :=
  ⨅ c : {c : ℂ // ‖c‖ = 1}, ∫⁻ v in rowSpan t r, ENNReal.ofReal ‖Z v - c.val‖

def jump (Z : ℝ → ℂ) (h v : ℝ) := ENNReal.ofReal ‖Z (v + h) - Z v‖

variable {Z : ℝ → ℂ}

theorem jump_measurable (m : Measurable Z) (h : ℝ) : Measurable (jump Z h) :=
  ((m.comp (measurable_id'.add_const h)).sub m).norm.ennreal_ofReal

private theorem within_window (m : Measurable Z) (r h t : ℝ) :
    (∫⁻ v in overlap r h t, jump Z h v) ≤ 2 * deviation Z r t := by
  let : Nonempty {c : ℂ // ‖c‖ = 1} := ⟨1, norm_one⟩
  rw [deviation, ENNReal.mul_iInf (by simp)]
  apply le_iInf
  intro c
  let f := fun v => ENNReal.ofReal ‖Z v - c.val‖
  have mf : Measurable f := (m.sub measurable_const).norm.ennreal_ofReal
  have one : (∫⁻ v in overlap r h t, f (v + h)) ≤ ∫⁻ v in rowSpan t r, f v := by
    rw [← lintegral_indicator (overlap_measurable ..),
      ← lintegral_indicator (show MeasurableSet (rowSpan t r) from measurableSet_Icc),
      ← lintegral_add_right_eq_self ((rowSpan t r).indicator f) h]
    apply lintegral_mono
    intro v
    dsimp only
    by_cases hv : v ∈ overlap r h t
    · rw [indicator_of_mem hv, indicator_of_mem (show v + h ∈ rowSpan t r from hv.2)]
    rw [indicator_of_notMem hv]
    exact zero_le
  have step (v : ℝ) : jump Z h v ≤ f v + f (v + h) := by
    unfold jump f
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), add_comm (‖Z v - c.val‖)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_sub_rev (Z v) c.val]
    exact norm_sub_le_norm_sub_add_norm_sub (Z (v + h)) c.val (Z v)
  apply (lintegral_mono (μ := volume.restrict (overlap r h t)) step).trans
  rw [lintegral_add_left mf, two_mul]
  exact add_le_add (lintegral_mono_set inter_subset_left) one

theorem from_windows (m : Measurable Z) (unit : ∀ x, ‖Z x‖ ≤ 1)
    (a b : ℝ) {r h : ℝ} (small : |h| < 2 * r) :
    (∫⁻ v in Icc a b, jump Z h v) ≤
      ENNReal.ofReal (2 / (2 * r - |h|)) * (∫⁻ t in Icc a b, deviation Z r t) +
        ENNReal.ofReal (4 * r) := by
  have bound (v) : jump Z h v ≤ 2 := by
    apply (ENNReal.ofReal_le_ofReal ((norm_sub_le ..).trans
      (add_le_add (unit (v + h)) (unit v)))).trans_eq
    norm_num
  apply (boundary (r := r) bound a b).trans
  apply add_le_add _ le_rfl
  have pos := sub_pos.mpr small
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pos).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc, ← ENNReal.ofReal_mul pos.le, mul_div_cancel₀ _ pos.ne',
    ENNReal.ofReal_ofNat, ← lintegral_const_mul' 2 _ (by simp)]
  exact (double_count (jump_measurable m h) a b r h).trans
    (lintegral_mono (within_window m r h))

end SquarePacking.Deficiency.WallShift
