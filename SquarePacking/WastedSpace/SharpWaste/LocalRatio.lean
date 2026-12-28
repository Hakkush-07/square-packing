module

public import SquarePacking.WastedSpace.SharpWaste.ShiftResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From an area fit to ratios on a smaller square

The original square and its translate use the same phase constant.
The upper bound is independent of the sign of the translation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

theorem integrableOn_column_error (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) (frame : UnitSquare) (c : ℂ)
    (z : Point) (r : ℝ) :
    IntegrableOn (fun p => ‖horizontalCharacter tile p - columnPhase frame c p‖) (box z r) := by
  simp_rw [column_error tile frame]
  have m := (measurable_rotatedPhase hd frame .horizontal).comp
    (measurable_swap.comp frame.continuous_coord.measurable)
  apply (integrableOn_const (C := 1 + ‖c‖) (compact_box _ _).measure_ne_top).mono'
    (m.sub measurable_const).norm.aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le ..).trans_eq (by simp only [Function.comp_apply, norm_rotatedPhase])

theorem local_ratio_bound (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (c : ℂ) {δ h e A B : ℝ} (hp : 0 < δ) (he : 0 < e)
    (hh : |h| ≤ 1 / e)
    (phase : e ^ 2 * (∫ p in box frame.center (10 / e),
      ‖horizontalCharacter tile p - columnPhase frame c p‖) ≤ A)
    (angle : e * (∫ p in box frame.center (2 * (1 / e)),
      |Real.sin (signedField tile δ p) - Real.sin frame.angle|) ≤ B) :
    e ^ 2 * (∫ p in box frame.center (2 * (1 / e)), sineResidual tile δ h p) ≤
      2 * A + 2 * Real.pi * B := by
  let z := frame.center
  let r := 2 * (1 / e)
  let H := horizontalCharacter tile
  let f := fun p => ‖H p - columnPhase frame c p‖
  let a : Point := (0, h)
  let S := fun p => |Real.sin (signedField tile δ p) - Real.sin frame.angle|
  let D := 2 * Real.pi * |h|
  have cg := (contDiff_signedField tile hd hp).continuous
  have cs : Continuous S := by unfold S; fun_prop
  have ig := integrableOn_box cs z r
  have int : ∀ y t, IntegrableOn f (box y t) := integrableOn_column_error hd frame c
  have nf (p) : 0 ≤ f p := norm_nonneg _
  have room : 1 / e ≤ 10 / e - r := by unfold r; rw [le_sub_iff_add_le]; field_simp; norm_num
  have inc : z + a ∈ box z (10 / e - r) := by
    simp only [mem_box_iff, Prod.fst_add, Prod.snd_add, a, add_sub_cancel_left, abs_zero]
    exact ⟨(abs_nonneg h).trans (hh.trans room), hh.trans room⟩
  obtain ⟨it, shift⟩ := shift_integral nf int inc
  have base := setIntegral_mono_set (int z (10 / e)) (ae_of_all _ nf)
    (Filter.Eventually.of_forall (box_mono z (show r ≤ 10 / e by linarith [abs_nonneg h])))
  have nn (p) : ‖H p‖ = 1 := norm_axialPhase ..
  have cmp : (∫ p in box z r, sineResidual tile δ h p) ≤
      (∫ p in box z r, (f (p + a) + f p) + D * S p) := by
    apply integral_mono (integrableOn_sineResidual hd hp h z r)
      ((it.add (int z r)).add (ig.const_mul D))
    exact fun p => (shiftResidual_change nn h _ (fun _ => Real.sin frame.angle) p).trans
      (add_le_add (shiftResidual_model h frame c p) le_rfl)
  have pair : IntegrableOn (fun p => f (p + a) + f p) (box z r) := it.add (int z r)
  rw [integral_add pair (ig.const_mul D), integral_add it (int z r),
    integral_const_mul] at cmp
  apply (mul_le_mul_of_nonneg_left cmp (sq_nonneg e)).trans
  rw [mul_add, mul_add]
  apply add_le_add
  · rw [two_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left shift (sq_nonneg _)).trans phase)
      ((mul_le_mul_of_nonneg_left base (sq_nonneg _)).trans phase)
  · have ns : 0 ≤ (∫ p in box z r, S p) := integral_nonneg fun _ => abs_nonneg _
    unfold D
    calc
      _ ≤ e ^ 2 * (2 * Real.pi * (1 / e) * ∫ p in box z r, S p) := by gcongr
      _ = 2 * Real.pi * (e * ∫ p in box z r, S p) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left angle (by positivity)

end SquarePacking.WastedSpace.SharpWaste
