module

public import SquarePacking.WastedSpace.SharpWaste.SectionFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A directional variation bound for an arbitrary reference angle

Both directions use the same physical waste and first moment. Only
the finite collection of tiles meeting the smaller physical square
can contribute. Its entire area lies inside the larger square.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

/-- The two characters in section coordinates. For the horizontal direction
the arguments are (q,p), for the vertical direction they are (p,q). -/
def rotatedPhase (tile : ι → UnitSquare) (frame : UnitSquare) (d : TransportDirection) :
    Point → ℂ := axialPhase (framedTile d frame ∘ tile)

@[simp] theorem norm_rotatedPhase (tile : ι → UnitSquare) (frame : UnitSquare)
    (d : TransportDirection) (p : Point) : ‖rotatedPhase tile frame d p‖ = 1 :=
  norm_axialPhase ..

theorem measurable_rotatedPhase
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (d : TransportDirection) : Measurable (rotatedPhase tile frame d) :=
  measurable_axialPhase (framed_disjoint hd d frame)

theorem rotatedPhase_interior
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (d : TransportDirection) {p : Point} {i : ι} (hp : p ∈ (tile i).openTile) :
    rotatedPhase tile frame d (sectionCoord d frame p) =
      gridPhase ((sectionCoord d frame p).2 -
        ((d.physical ((tile i).canonical.coord p)).2 + 1 / 2)) := by
  have hi := (sectionCoord_mem d frame (tile i) p).mpr hp
  change axialPhase (framedTile d frame ∘ tile) _ = _
  rw [axialPhase_interior (tile := framedTile d frame ∘ tile)
    (framed_disjoint hd d frame) (i := i) hi, UnitSquare.verticalPhase,
    UnitSquare.verticalLift, Function.comp_apply, coord_framedTile]

theorem rotatedPhase_gap (frame : UnitSquare) (d : TransportDirection) {p : Point}
    (hp : p ∈ gaps tile) :
    rotatedPhase tile frame d (sectionCoord d frame p) = gridPhase (sectionCoord d frame p).2 := by
  have out (i) : sectionCoord d frame p ∉ (framedTile d frame (tile i)).openTile :=
    fun h => hp (mem_iUnion.mpr ⟨i, (sectionCoord_mem ..).mp h⟩)
  simp [rotatedPhase, axialPhase, tileForward, indicator_of_notMem, out]

theorem framed_gap_area
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (d : TransportDirection) {R r : ℝ} (buf : 2 * R + 1 ≤ r) :
    volume.real (box 0 R ∩ gaps (framedTile d frame ∘ tile)) ≤ boxWaste tile frame.center r := by
  let S := box 0 R ∩ gaps (framedTile d frame ∘ tile)
  have ms : MeasurableSet S := (measurableSet_box 0 R).inter (measurable_gaps _)
  have sub : sectionCoord d frame ⁻¹' S ⊆ box frame.center (2 * R) ∩ gaps tile := by
    intro p hp
    refine ⟨sectionCoord_inside d frame hp.1, ?_⟩
    intro mem
    obtain ⟨i, hi⟩ := mem_iUnion.mp mem
    exact hp.2 (mem_iUnion.mpr ⟨i, (sectionCoord_mem ..).mpr hi⟩)
  change volume.real S ≤ _
  rw [measureReal_def, ← volume_sectionCoord d frame ms]
  exact (ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_left
    (compact_box _ _).measure_ne_top) (measure_mono sub)).trans (gap_area_le hd frame.center buf)

/-- A pointwise majorant for the full variation. This also controls traces
that select different points on each line. -/
structure VariationBound (F : Point → ℂ) (R : ℝ) (B : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ B x
  integrable : IntegrableOn B (spanI R)
  variation : ∀ x ∈ spanI R, eVariationOn (fun t => F (x, t)) (spanI R) ≤ ENNReal.ofReal (B x)

/-- Finite-scale bound in physical units, valid before imposing smallness
or choosing the frame angle to be the reference mean. -/
theorem exists_rotated_variation
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (d : TransportDirection) {R r : ℝ} (hr : 0 ≤ R) (buf : 2 * R + 2 ≤ r) :
    ∃ B, VariationBound (rotatedPhase tile frame d) R B ∧
      (∫ x in spanI R, B x) ≤ 2 * Real.pi * boxWaste tile frame.center r +
        (2 * Real.pi + 8) * ∫ p in box frame.center r, angleError tile frame.angle p := by
  let q := framedTile d frame ∘ tile
  have hq : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile :=
    framed_disjoint hd d frame
  obtain ⟨s, hs⟩ := exists_box_tiles hd frame.center (2 * R)
  have cover (p) (hp : p ∈ box 0 R) (i) (hi : p ∈ (q i).openTile) : i ∈ s := by
    obtain ⟨y, rfl⟩ := sectionCoord_surjective d frame p
    exact (hs i).mpr ⟨y, sectionCoord_inside d frame hp,
      (tile i).openTile_subset_closedTile ((sectionCoord_mem ..).mp hi)⟩
  have sw : (∑ i ∈ s, |(q i).angle|) ≤
      ∫ p in box frame.center r, angleError tile frame.angle p := by
    simp only [q, Function.comp_apply, abs_framedTile_angle]
    exact sum_angleError_le hd s _ fun i hi => tile_inside_box buf _ ((hs i).mp hi)
  obtain ⟨int, est⟩ := integral_lineBudget_le hq s R cover
  refine ⟨lineBudget q s R, ⟨lineBudget_nonneg hq s R, int, ?_⟩, est.trans ?_⟩
  · intro x hx
    exact axial_variation_le hq s hr x fun t ht =>
      cover (x, t) (by rw [centered_box]; exact ⟨hx, ht⟩)
  · have gaps := framed_gap_area hd frame d (by linarith : 2 * R + 1 ≤ r)
    exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add gaps sw) (by positivity))
      (mul_le_mul_of_nonneg_left sw (by norm_num : (0 : ℝ) ≤ 8))).trans_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste
