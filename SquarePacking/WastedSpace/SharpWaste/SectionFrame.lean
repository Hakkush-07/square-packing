module

public import SquarePacking.WastedSpace.SharpWaste.LocalGaps
public import SquarePacking.WastedSpace.SharpWaste.LineIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rotating a packing to the reference frame

The frame's center and angle specify the origin and orientation of
the new coordinates. In both directions the second coordinate runs
along the section. Canonicalize each tile before subtracting the angle.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Section coordinates are (p,q) vertically and (q,p) horizontally. -/
def sectionCoord (d : TransportDirection) (frame : UnitSquare) (p : Point) : Point :=
  d.physical (frame.coord p)

theorem sectionCoord_surjective (d : TransportDirection) (frame : UnitSquare) :
    Function.Surjective (sectionCoord d frame) := by
  intro p
  obtain ⟨⟨x, y⟩, rfl⟩ := d.physical.surjective p
  exact ⟨frame.verticalLine x y, by rw [sectionCoord, frame.coord_verticalLine]⟩

theorem volume_sectionCoord (d : TransportDirection) (frame : UnitSquare)
    {U : Set Point} (hU : MeasurableSet U) :
    volume (sectionCoord d frame ⁻¹' U) = volume U := by
  change volume (frame.coord ⁻¹' (d.physical ⁻¹' U)) = _
  rw [frame.measurePreserving_coord.measure_preimage
    (hU.preimage d.physical.continuous.measurable).nullMeasurableSet, d.volume_preimage_physical]

/-- A square of half-side R in the moving frame lies in the physical
square of half-side 2R. -/
theorem sectionCoord_inside (d : TransportDirection) (frame : UnitSquare)
    {p : Point} {R : ℝ} (h : sectionCoord d frame p ∈ box 0 R) :
    p ∈ box frame.center (2 * R) := by
  have h' : frame.coord p ∈ box 0 R := by
    cases d with
    | vertical => exact h
    | horizontal => rw [centered_box] at h ⊢; exact ⟨h.2, h.1⟩
  simp only [mem_box_iff, Prod.fst_zero, Prod.snd_zero, sub_zero] at h'
  have term {u : ℝ} (hu : |u| ≤ R) {v : ℝ} (hv : |v| ≤ 1) : |u * v| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
  have s := Real.abs_sin_le_one frame.angle
  have c := Real.abs_cos_le_one frame.angle
  have rev := frame.verticalLine_coord p
  let w := frame.coord p
  have hx : p.1 - frame.center.1 = w.1 * Real.cos frame.angle - w.2 * Real.sin frame.angle := by
    have eq := congrArg Prod.fst rev
    change frame.center.1 + w.1 * Real.cos frame.angle - w.2 * Real.sin frame.angle = p.1 at eq
    linarith
  have hy : p.2 - frame.center.2 = w.1 * Real.sin frame.angle + w.2 * Real.cos frame.angle := by
    have eq := congrArg Prod.snd rev
    change frame.center.2 + w.1 * Real.sin frame.angle + w.2 * Real.cos frame.angle = p.2 at eq
    linarith
  rw [mem_box_iff, hx, hy, two_mul]
  exact ⟨(abs_sub _ _).trans (add_le_add (term h'.1 c) (term h'.2 s)),
    (abs_add_le ..).trans (add_le_add (term h'.1 s) (term h'.2 c))⟩

def relativeTile (frame q : UnitSquare) : UnitSquare :=
  ⟨frame.coord q.center, q.signedAngle - frame.angle⟩

theorem coord_relativeTile (frame q : UnitSquare) (p : Point) :
    (relativeTile frame q).coord (frame.coord p) = q.canonical.coord p := by
  ext <;> simp only [UnitSquare.coord, relativeTile, UnitSquare.canonical,
    Real.cos_sub, Real.sin_sub]
  · linear_combination
      ((p.1 - q.center.1) * Real.cos q.signedAngle + (p.2 - q.center.2) * Real.sin q.signedAngle) *
        Real.sin_sq_add_cos_sq frame.angle
  · linear_combination
      (-(p.1 - q.center.1) * Real.sin q.signedAngle + (p.2 - q.center.2) * Real.cos q.signedAngle) *
        Real.sin_sq_add_cos_sq frame.angle

/-- Tile in the section frame, keeping its actual signed deviation. -/
def framedTile (d : TransportDirection) (frame q : UnitSquare) : UnitSquare :=
  match d with
  | .vertical => relativeTile frame q
  | .horizontal => (relativeTile frame q).swapAxes

theorem abs_framedTile_angle (d : TransportDirection) (frame q : UnitSquare) :
    |(framedTile d frame q).angle| = |q.signedAngle - frame.angle| := by
  cases d <;> simp only [framedTile, relativeTile, UnitSquare.swapAxes, abs_neg]

theorem coord_framedTile (d : TransportDirection) (frame q : UnitSquare) (p : Point) :
    (framedTile d frame q).coord (sectionCoord d frame p) = d.physical (q.canonical.coord p) := by
  cases d with
  | vertical => exact coord_relativeTile frame q p
  | horizontal =>
    change (relativeTile frame q).swapAxes.coord (frame.coord p).swap = _
    rw [UnitSquare.coord_swapAxes, Prod.swap_swap, coord_relativeTile]
    rfl

theorem sectionCoord_mem (d : TransportDirection) (frame q : UnitSquare) (p : Point) :
    sectionCoord d frame p ∈ (framedTile d frame q).openTile ↔ p ∈ q.openTile := by
  have h : frame.coord p ∈ (relativeTile frame q).openTile ↔ p ∈ q.openTile := by
    conv_rhs => rw [← q.openTile_canonical]
    simp only [UnitSquare.openTile, mem_preimage, coord_relativeTile]
  cases d with
  | vertical => exact h
  | horizontal =>
    change (frame.coord p).swap ∈ (relativeTile frame q).swapAxes.openTile ↔ _
    rwa [UnitSquare.openTile_swapAxes, mem_preimage, Prod.swap_swap]

theorem framed_disjoint {ι : Type*} {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (d : TransportDirection) (frame : UnitSquare) :
    Pairwise fun i j => Disjoint (framedTile d frame (tile i)).openTile
      (framedTile d frame (tile j)).openTile := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨x, rfl⟩ := sectionCoord_surjective d frame p
  exact disjoint_left.mp (hd hij) ((sectionCoord_mem ..).mp hi) ((sectionCoord_mem ..).mp hj)

end SquarePacking.WastedSpace.SharpWaste
