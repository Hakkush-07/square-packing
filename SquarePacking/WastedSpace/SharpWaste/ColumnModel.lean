module

public import SquarePacking.WastedSpace.SharpWaste.VerticalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The horizontal character on a vertically flat square

At a fixed abscissa the model changes by exactly −h sin β turns
between two heights separated by h.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

def columnPhase (frame : UnitSquare) (c : ℂ) (p : Point) :=
  affinePhase frame.swapAxes c p.swap

theorem columnPhase_shift (frame : UnitSquare) (c : ℂ) (p : Point) (h : ℝ) :
    columnPhase frame c (p + (0, h)) =
      columnPhase frame c p * gridPhase (-h * Real.sin frame.angle) := by
  simp only [columnPhase, affinePhase_eq, UnitSquare.swapAxes, Real.sin_neg, Real.cos_neg,
    Prod.fst_swap, Prod.snd_swap, Prod.fst_add, Prod.snd_add, add_zero]
  rw [mul_assoc _ _ (gridPhase (-h * _)), ← gridPhase_add]
  congr 2
  ring

theorem column_error (tile : ι → UnitSquare) (frame : UnitSquare) (c : ℂ) (p : Point) :
    ‖horizontalCharacter tile p - columnPhase frame c p‖ =
      ‖rotatedPhase tile frame .horizontal (frame.coord p).swap - c‖ := by
  have off : horizontalOffset frame (frame.coord p).swap = p.1 - (frame.coord p).1 := by
    have eq := congrArg Prod.fst (frame.verticalLine_coord p)
    simp only [UnitSquare.verticalLine] at eq
    simp only [horizontalOffset, Prod.fst_swap, Prod.snd_swap]
    linarith
  rw [columnPhase, affinePhase, horizontalCharacter_eq tile frame, off,
    UnitSquare.coord_swapAxes, Prod.swap_swap, Prod.snd_swap, Prod.snd_swap, ← mul_sub,
    norm_mul, norm_gridPhase, one_mul]

theorem column_transfer_of_measurable
    (frame : UnitSquare) (c : ℂ) {R r : ℝ} (sub : 2 * r ≤ R)
    (meas : Measurable (rotatedPhase tile frame .horizontal)) :
    (∫ p in box frame.center r, ‖horizontalCharacter tile p - columnPhase frame c p‖) ≤
      ∫ u in box 0 R, ‖rotatedPhase tile frame .horizontal u - c‖ := by
  let w := fun u => ‖rotatedPhase tile frame .horizontal u - c‖
  have sw : (∫ u in box 0 R, w u.swap) = ∫ u in box 0 R, w u := by
    rw [restrict_centered_box]
    exact integral_prod_swap w
  have lift := frame.measurePreserving_coord.setIntegral_preimage_emb
    (frame.continuous_coord.measurable.measurableEmbedding frame.coord_injective)
    (fun u => w u.swap) (box 0 R)
  have int : IntegrableOn (fun p => w (frame.coord p).swap) (frame.coord ⁻¹' box 0 R) := by
    have m := meas.comp
      (measurable_swap.comp frame.continuous_coord.measurable)
    have size : volume (frame.coord ⁻¹' box 0 R) ≠ ⊤ := by
      apply ne_top_of_le_ne_top (show volume (box frame.center (2 * R)) ≠ ⊤ from
        (compact_box _ _).measure_ne_top)
      exact measure_mono fun p hp => sectionCoord_inside .vertical frame hp
    apply (integrableOn_const (C := 1 + ‖c‖) size).mono'
      (m.sub measurable_const).norm.aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans_eq (by simp only [Function.comp_apply, norm_rotatedPhase])
  simp_rw [column_error tile frame]
  change _ ≤ ∫ u in box 0 R, w u
  rw [← sw, ← lift]
  exact setIntegral_mono_set int (ae_of_all _ fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun p hp => box_mono _ sub (coord_in_double_box frame hp))

/-- One model on the inner square, for both signs of the vertical shift. -/
theorem column_transfer
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (c : ℂ) {R r : ℝ} (sub : 2 * r ≤ R) :
    (∫ p in box frame.center r, ‖horizontalCharacter tile p - columnPhase frame c p‖) ≤
      ∫ u in box 0 R, ‖rotatedPhase tile frame .horizontal u - c‖ :=
  column_transfer_of_measurable frame c sub (measurable_rotatedPhase hd frame .horizontal)

theorem local_column_model :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {M e α : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 → 0 < α → α ≤ 1 / 4 →
      boxWaste tile z (100 * M / e) ≤ η * α →
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      let frame := profileFrame tile z M e
      α * e ≤ |Real.sin frame.angle| →
      ∀ b : ℂ, e ^ 2 * (∫ p in box z (10 * M / e), ‖verticalCharacter tile p - b‖) ≤ α * M ^ 2 →
      ∃ c : ℂ, ‖c‖ = 1 ∧
        e ^ 2 * (∫ p in box z (M / e), ‖horizontalCharacter tile p - columnPhase frame c p‖) ≤
          6 * M * (C * M ^ 2 * boxWaste tile z (100 * M / e) / α) := by
  obtain ⟨C, η, hc, hη, model⟩ := exists_model_profile.{0}
  refine ⟨C, η, hc, hη, ?_⟩
  intro ι tile hd z M e α hm he he' ha ha' low i hi small frame freq b flat
  obtain ⟨c, hc, _, area⟩ := model tile hd z hm he he' ha ha' low i hi small
    .horizontal .vertical (by intro h; cases h) (fun vb cost =>
      exists_vertical_test hd frame hm he ha ha' freq b flat vb cost)
  have sub : 2 * (M / e) ≤ 3 * M / e := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  exact ⟨c, hc, (mul_le_mul_of_nonneg_left (column_transfer hd frame c sub)
    (sq_nonneg e)).trans area⟩

end SquarePacking.WastedSpace.SharpWaste
