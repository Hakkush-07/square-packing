module

public import SquarePacking.WastedSpace.SharpWaste.HorizontalCharacter
public import SquarePacking.WastedSpace.UniformWaste
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A transverse displacement detects the horizontal phase

Translate a half-size square through an exact phase increment α. Both
copies fit inside the test square. The comparison only needs a lower
bound for the absolute transverse frequency.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem translate_separation {R α t : ℝ} (hr : 0 ≤ R) (ht : |t| ≤ R / 2)
    {w : Point → ℝ} (cw : Continuous w) (nw : ∀ p, 0 ≤ w p)
    (sep : ∀ p, 4 * α ≤ w p + w ((t, 0) + p)) :
    2 * α * R ^ 2 ≤ ∫ p in box 0 R, w p := by
  let v : Point := (t, 0)
  have inc : box v (R / 2) ⊆ box 0 R := by
    intro p hp
    simp only [mem_box_iff, v, Prod.fst_zero, Prod.snd_zero, sub_zero] at hp ⊢
    exact ⟨by linarith [abs_sub_abs_le_abs_sub p.1 t, hp.1], by linarith [hp.2]⟩
  have small : box 0 (R / 2) ⊆ box 0 R := box_mono _ (by linarith)
  have comp {z : Point} (h : box z (R / 2) ⊆ box 0 R) :
      (∫ p in box z (R / 2), w p) ≤ ∫ p in box 0 R, w p :=
    setIntegral_mono_set (integrableOn_box cw _ _) (ae_of_all _ nw) (Filter.Eventually.of_forall h)
  have shifted := comp inc
  rw [integral_box_translate v] at shifted
  have vs : Continuous (fun p => w (v + p)) := cw.comp (continuous_const.add continuous_id')
  have hi : IntegrableOn (fun p => w p + w (v + p)) (box 0 (R / 2)) :=
    (integrableOn_box cw _ _).add (integrableOn_box vs _ _)
  have test := integral_mono (integrableOn_const (C := 4 * α)
    (compact_box _ _).measure_ne_top) hi sep
  rw [setIntegral_const, area_box _ (by positivity), smul_eq_mul,
    integral_add (integrableOn_box cw _ _) (integrableOn_box vs _ _)] at test
  linarith only [test, shifted, comp small]

/-- The unit affine phase cannot be close to any constant if its
transverse frequency, in units of the inverse box size, is large enough. -/
theorem offset_separation (frame : UnitSquare) {R α : ℝ} (hr : 0 < R)
    (ha : 0 < α) (ha' : α ≤ 1 / 4) (freq : α ≤ R / 2 * |Real.sin frame.angle|)
    (b : ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    2 * α * R ^ 2 ≤ ∫ u in box 0 R, ‖gridPhase (horizontalOffset frame u) * c - b‖ := by
  let t := α / Real.sin frame.angle
  have sn : 0 < |Real.sin frame.angle| := pos_of_mul_pos_right (ha.trans_le freq) (by positivity)
  have ht : |t| ≤ R / 2 := by
    unfold t
    rw [abs_div, abs_of_pos ha, div_le_iff₀ sn]
    exact freq
  have mo : Continuous (horizontalOffset frame) := by unfold horizontalOffset; fun_prop
  apply translate_separation hr.le ht
    (((continuous_gridPhase.comp mo).mul continuous_const).sub continuous_const).norm
    (fun _ => norm_nonneg _)
  intro p
  let v := (t, (0 : ℝ)) + p
  have eq : horizontalOffset frame p = α + horizontalOffset frame v := by
    have step : t * Real.sin frame.angle = α := div_mul_cancel₀ _ (abs_pos.mp sn)
    simp only [horizontalOffset, v, Prod.fst_add, Prod.snd_add, zero_add, add_mul, step]
    ring
  have zero : round α = 0 := round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  have h := (boundaryPhaseDefect_bounds α).1
  rw [integerDistance, zero, Int.cast_zero, sub_zero, abs_of_pos ha] at h
  have gap : ‖gridPhase (horizontalOffset frame p) * c -
      gridPhase (horizontalOffset frame v) * c‖ = boundaryPhaseDefect α := by
    rw [eq, gridPhase_add, ← sub_mul, ← sub_one_mul, norm_mul, norm_mul,
      norm_gridPhase, hc, mul_one, mul_one]
    rfl
  refine (h.trans_eq gap.symm).trans ?_
  exact (norm_sub_le_norm_sub_add_norm_sub _ b _).trans_eq (by rw [norm_sub_rev b]; rfl)

end SquarePacking.WastedSpace.SharpWaste
