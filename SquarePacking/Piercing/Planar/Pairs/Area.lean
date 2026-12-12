module

public import SquarePacking.Piercing.Planar.Overlap.Shape
public import SquarePacking.Piercing.Planar.Frame

/-! # Areas of sets of square centres

For a fixed orientation the possible centres for a mark form another
unit square. Two marks contribute a rectangle of overlap in the same frame.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Set

theorem square_coord_bounds (x y : ℝ) :
    |x - y| ≤ 1 / 2 ↔ y - 1 / 2 ≤ x ∧ x ≤ y + 1 / 2 := by
  rw [abs_le]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- Pull a rectangle back to the original frame to compute its area.
The positive parts also cover the case of disjoint intervals. -/
theorem projected_box_area (R : Frame) (lo hi : Point 2) :
    volume.real (project R ⁻¹' Icc lo hi) = max (hi 0 - lo 0) 0 * max (hi 1 - lo 1) 0 := by
  have he : project R = (square R 0).coord := by
    funext x
    rw [UnitCube.coord]
    change _ = (square R 0).frame (x - 0)
    rw [sub_zero]
    rfl
  rw [he, (square R 0).measurePreserving_coord.measureReal_preimage
    measurableSet_Icc.nullMeasurableSet, measureReal_def, Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal']

private theorem widths (x y : ℝ) :
    min (x + 1 / 2) (y + 1 / 2) - max (x - 1 / 2) (y - 1 / 2) = 1 - |x - y| := by
  rcases le_total x y with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring

theorem pair_area (R : Frame) (p q : Point 2) :
    volume.real ((square R p).closedTile ∩ (square R q).closedTile) =
    overlap |project R p 0 - project R q 0| |project R p 1 - project R q 1| := by
  let lo (i) := max (project R p i - 1 / 2) (project R q i - 1 / 2)
  let hi (i) := min (project R p i + 1 / 2) (project R q i + 1 / 2)
  have eq : (square R p).closedTile ∩ (square R q).closedTile =
      project R ⁻¹' Icc lo hi := by
    ext x
    simp only [mem_inter_iff, mem_square, mem_preimage, mem_Icc, Pi.le_def, lo, hi,
      max_le_iff, le_min_iff, square_coord_bounds, forall_and, and_assoc, and_left_comm]
  rw [eq, projected_box_area]
  simp only [hi, lo, widths, overlap]

end SquarePacking.Piercing.Planar
