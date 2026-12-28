module

public import SquarePacking.WastedSpace.SharpWaste.RotatedProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Returning a constant profile to physical coordinates

Use the background on every point outside tile interiors. With this
convention undoing the rotation is a pointwise identity, including on
tile edges. The absolute origin contributes a single constant factor.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

/-- Uncut vertical phase in the original axes. -/
def verticalCharacter (tile : ι → UnitSquare) : Point → ℂ :=
  axialPhase (UnitSquare.canonical ∘ tile)

/-- The affine phase produced by a constant `c` in the moving frame. -/
def affinePhase (frame : UnitSquare) (c : ℂ) (p : Point) : ℂ :=
  gridPhase (p.2 - (frame.coord p).2) * c

theorem affinePhase_eq (frame : UnitSquare) (c : ℂ) (p : Point) :
    affinePhase frame c p =
      (gridPhase (frame.center.2 * Real.cos frame.angle -
        frame.center.1 * Real.sin frame.angle) * c) *
        gridPhase (p.1 * Real.sin frame.angle + p.2 * (1 - Real.cos frame.angle)) := by
  have eq : p.2 - (frame.coord p).2 = frame.center.2 * Real.cos frame.angle -
      frame.center.1 * Real.sin frame.angle +
      (p.1 * Real.sin frame.angle + p.2 * (1 - Real.cos frame.angle)) := by
    unfold UnitSquare.coord
    ring
  rw [affinePhase, eq, gridPhase_add]
  ring

theorem norm_affinePhase (frame : UnitSquare) (c : ℂ) (p : Point) :
    ‖affinePhase frame c p‖ = ‖c‖ := by
  rw [affinePhase, norm_mul, norm_gridPhase, one_mul]

/-- Rotation preserves the intrinsic coordinate exactly, even for a tile
whose relative angle would be changed by a second canonicalization. -/
theorem verticalCharacter_eq (tile : ι → UnitSquare) (frame : UnitSquare) (p : Point) :
    verticalCharacter tile p = gridPhase (p.2 - (frame.coord p).2) *
      rotatedPhase tile frame .vertical (frame.coord p) := by
  have eq (i) : tileForward (framedTile .vertical frame (tile i)) (frame.coord p) =
      tileForward (tile i).canonical p := by
    have mem : frame.coord p ∈ (framedTile .vertical frame (tile i)).openTile ↔
        p ∈ (tile i).canonical.openTile := by
      rw [UnitSquare.openTile_canonical]
      exact sectionCoord_mem .vertical frame (tile i) p
    by_cases h : p ∈ (tile i).canonical.openTile
    · rw [tileForward, tileForward, indicator_of_mem (mem.mpr h), indicator_of_mem h]
      simp only [framedTile, coord_relativeTile]
    · rw [tileForward, tileForward, indicator_of_notMem (mt mem.mp h), indicator_of_notMem h]
  simp only [verticalCharacter, rotatedPhase, axialPhase, Function.comp_apply, eq,
    ← gridPhase_add, sub_add_sub_cancel]

def affineError (tile : ι → UnitSquare) (frame : UnitSquare) (c : ℂ) (p : Point) : ℝ :=
  ‖verticalCharacter tile p - affinePhase frame c p‖

theorem affineError_eq (tile : ι → UnitSquare) (frame : UnitSquare) (c : ℂ) (p : Point) :
    affineError tile frame c p = ‖rotatedPhase tile frame .vertical (frame.coord p) - c‖ := by
  rw [affineError, verticalCharacter_eq tile frame, affinePhase, ← mul_sub, norm_mul,
    norm_gridPhase, one_mul]

theorem measurable_affineError
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (c : ℂ) : Measurable (affineError tile frame c) := by
  rw [show affineError tile frame c = _ from funext (affineError_eq tile frame c)]
  exact (((measurable_rotatedPhase hd frame .vertical).comp
    frame.continuous_coord.measurable).sub measurable_const).norm

theorem integrableOn_affineError
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (c : ℂ) (r : ℝ) :
    IntegrableOn (affineError tile frame c) (box frame.center r) := by
  apply (integrableOn_const (C := 1 + ‖c‖) (compact_box _ _).measure_ne_top).mono'
    (measurable_affineError hd frame c).aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [affineError_eq, Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le ..).trans_eq (by rw [norm_rotatedPhase])

end SquarePacking.WastedSpace.SharpWaste
