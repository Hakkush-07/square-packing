module

public import SquarePacking.WastedSpace.SharpWaste.DiagonalSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The diagonal test on a packing in a reference frame

Use the same two angles, the same test and the same point of the plane
for every application of the tile comparison. The frame need not yet be
the mean-angle frame.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {R r e : ℝ} {a b : ℝ → ℂ} {ι : Type*} {tile : ι → UnitSquare}

/-- The sum of the tile errors and the contribution from uncovered area.
The budget is evaluated in physical coordinates, with an arbitrary angle. -/
theorem packing_diagonal_residual
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (hr : 0 ≤ R) (buf : 2 * R + 2 ≤ r) (he : 0 ≤ e) (he' : e ≤ 1)
    (ha : DiagonalTest R e a) (hb : DiagonalTest R e b) :
    let F := rotatedPhase tile frame .horizontal
    let G := rotatedPhase tile frame .vertical
    let d := angleError tile frame.angle
    ‖∫ p in box 0 R, diagonalResidual a b (F ∘ Prod.swap) G p‖ ≤
      diagonalCost R e * (e * (∫ p in box frame.center r, d p) +
        (∫ p in box frame.center r, d p ^ 2) + boxWaste tile frame.center r) := by
  intro F G d
  let q := framedTile .vertical frame ∘ tile
  have hq : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile :=
    framed_disjoint hd .vertical frame
  have mh : Measurable (F ∘ Prod.swap) :=
    (measurable_rotatedPhase hd frame .horizontal).comp measurable_swap
  have mv : Measurable G := measurable_rotatedPhase hd frame .vertical
  have nh (p) : ‖(F ∘ Prod.swap) p‖ ≤ 1 := (norm_rotatedPhase ..).le
  have nv (p) : ‖G p‖ ≤ 1 := (norm_rotatedPhase ..).le
  let f := diagonalResidual a b (F ∘ Prod.swap) G
  have hi : Integrable f := integrable_diagonalResidual ha hb mh mv nh nv
  have out : ∀ p ∉ box 0 R, f p = 0 := fun _ hp => diagonalResidual_outside ha hb hp
  obtain ⟨s, hs⟩ := exists_box_tiles hd frame.center (2 * R)
  have cover (p) (hp : p ∈ box 0 R) (i) (hi : p ∈ (q i).openTile) : i ∈ s := by
    obtain ⟨y, rfl⟩ := sectionCoord_surjective .vertical frame p
    exact (hs i).mpr ⟨y, sectionCoord_inside .vertical frame hp,
      (tile i).openTile_subset_closedTile ((sectionCoord_mem ..).mp hi)⟩
  have tile_est (i : ι) : ‖∫ p in (q i).openTile, f p‖ ≤
      diagonalCost R e * (e * |(q i).angle| + |(q i).angle| ^ 2) := by
    rw [sq_abs]
    apply tile_diagonal_residual ha hb hr he he' (q i) mh mv nh nv
    intro p hp
    have mem : p.swap ∈ (q i).swapAxes.openTile := by simpa using hp
    exact ⟨axialPhase_interior (tile := framedTile .horizontal frame ∘ tile)
      (framed_disjoint hd .horizontal frame) (i := i) mem, axialPhase_interior hq hp⟩
  have pos := (diagonalCost_pos R e).le
  have tiles : ‖∑ i ∈ s, ∫ p in (q i).openTile, f p‖ ≤ diagonalCost R e *
      (e * (∫ p in box frame.center r, d p) + ∫ p in box frame.center r, d p ^ 2) := by
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (fun i _ => tile_est i)).trans
    rw [← Finset.mul_sum]
    simp only [q, Function.comp_apply, abs_framedTile_angle]
    exact mul_le_mul_of_nonneg_left (sum_angleMoments_le hd he s frame.angle fun i h =>
      tile_inside_box buf _ ((hs i).mp h)) pos
  have gap := framed_gap_area hd frame .vertical (by linarith : 2 * R + 1 ≤ r)
  have fin : volume (box 0 R ∩ gaps q) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (compact_box _ _).measure_lt_top
  have holes := (norm_setIntegral_le_of_norm_le_const (f := f) fin
    (fun p _ => diagonalResidual_le ha hb hr he he' nh nv p)).trans
      (mul_le_mul_of_nonneg_left gap pos)
  rw [integral_tiles_and_gaps hq s cover hi out, mul_add (diagonalCost R e)]
  exact (norm_add_le ..).trans (add_le_add tiles holes)

end SquarePacking.WastedSpace.SharpWaste
