module

public import SquarePacking.WastedSpace.SharpWaste.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Detecting a vertical profile

The offset of the vertical character in section coordinates is the
horizontal offset of the reflected frame. Reflect only that frame.
This avoids any choice of representative for a diagonal tile.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

theorem vertical_offset_of_integrable
    (frame : UnitSquare) (b : ℂ) {R r : ℝ} (sub : 2 * R ≤ r)
    (hi : IntegrableOn (fun p => ‖verticalCharacter tile p - b‖) (box frame.center r)) :
    let F := rotatedPhase tile frame .vertical
    (∫ u in box 0 R, ‖gridPhase (horizontalOffset frame.swapAxes u) * F u - b‖) ≤
      ∫ p in box frame.center r, ‖verticalCharacter tile p - b‖ := by
  intro F
  let w := fun u => ‖gridPhase (horizontalOffset frame.swapAxes u) * F u - b‖
  have lift := frame.measurePreserving_coord.setIntegral_preimage_emb
    (frame.continuous_coord.measurable.measurableEmbedding frame.coord_injective) w (box 0 R)
  have eq : (fun p => w (frame.coord p)) = fun p => ‖verticalCharacter tile p - b‖ := by
    funext p
    have off : horizontalOffset frame.swapAxes (frame.coord p) = p.2 - (frame.coord p).2 := by
      have cmp := congrArg Prod.snd (frame.verticalLine_coord p)
      simp only [UnitSquare.verticalLine] at cmp
      simp only [horizontalOffset, UnitSquare.swapAxes, Prod.fst_swap, Real.cos_neg, Real.sin_neg]
      linarith
    unfold w
    rw [verticalCharacter_eq tile frame, off]
  have inside : frame.coord ⁻¹' box 0 R ⊆ box frame.center r := by
    intro p hp
    exact box_mono _ sub (sectionCoord_inside .vertical frame hp)
  change (∫ u in box 0 R, w u) ≤ _
  rw [← lift, eq]
  exact setIntegral_mono_set hi
    (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall inside)

theorem vertical_offset_integral
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (b : ℂ) {R r : ℝ} (sub : 2 * R ≤ r) :
    let F := rotatedPhase tile frame .vertical
    (∫ u in box 0 R, ‖gridPhase (horizontalOffset frame.swapAxes u) * F u - b‖) ≤
      ∫ p in box frame.center r, ‖verticalCharacter tile p - b‖ :=
  vertical_offset_of_integrable frame b sub (integrableOn_vertical_distance hd _ _ _)

theorem exists_vertical_test
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) {M e α : ℝ} (hm : 10 ≤ M) (he : 0 < e)
    (ha : 0 < α) (ha' : α ≤ 1 / 4) (freq : α * e ≤ |Real.sin frame.angle|)
    (b : ℂ) (flat : e ^ 2 * (∫ p in box frame.center (10 * M / e),
      ‖verticalCharacter tile p - b‖) ≤ α * M ^ 2)
    {B : ℝ → ℝ} (var : VariationBound (rotatedPhase tile frame .vertical) (3 * M / e) B)
    (small : e * (∫ x in spanI (3 * M / e), B x) ≤ α * M / 2) :
    ∃ a, DiagonalTest (3 * M) 1 a ∧
      α * M / 4 ≤
        ‖profileTest a (scaledPhase (rotatedPhase tile frame .vertical) e) (3 * M)‖ := by
  have sub : 2 * (3 * M / e) ≤ 10 * M / e := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  have band : α * e ≤ |Real.sin frame.swapAxes.angle| := by
    simpa only [UnitSquare.swapAxes, Real.sin_neg, abs_neg] using freq
  exact exists_offset_test (measurable_rotatedPhase hd frame .vertical)
    (norm_rotatedPhase tile frame .vertical) frame.swapAxes hm he ha ha' band b
    ((mul_le_mul_of_nonneg_left (vertical_offset_integral hd frame b sub)
      (sq_nonneg e)).trans flat) var small

end SquarePacking.WastedSpace.SharpWaste
