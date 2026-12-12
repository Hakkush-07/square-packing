module

public import SquarePacking.Piercing.Planar.Pairs.Area

/-! # Area of the common intersection of three parallel squares

In each coordinate the remaining length is the positive part of one
minus the span of the three projected centres.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory Set

/-- Half the distance travelled in a closed tour of three points on a line. -/
def span3 (x y z : ℝ) := (|x - y| + |y - z| + |z - x|) / 2

theorem span3_eq (x y z : ℝ) :
    span3 x y z = max (max x y) z - min (min x y) z := by
  simp only [span3, abs_eq_max_neg, max_def, min_def]
  grind

private theorem widths (x y z : ℝ) :
    min (min (x + 1 / 2) (y + 1 / 2)) (z + 1 / 2) -
      max (max (x - 1 / 2) (y - 1 / 2)) (z - 1 / 2) = 1 - span3 x y z := by
  simp only [min_add_add_right, max_sub_sub_right, span3_eq]
  ring

theorem triple_area (R : Frame) (p q r : Point 2) :
    volume.real ((square R p).closedTile ∩ (square R q).closedTile ∩ (square R r).closedTile) =
      overlap (span3 (project R p 0) (project R q 0) (project R r 0))
        (span3 (project R p 1) (project R q 1) (project R r 1)) := by
  let lo i := max (max (project R p i - 1 / 2) (project R q i - 1 / 2)) (project R r i - 1 / 2)
  let hi i := min (min (project R p i + 1 / 2) (project R q i + 1 / 2)) (project R r i + 1 / 2)
  have eq : (square R p).closedTile ∩ (square R q).closedTile ∩ (square R r).closedTile =
      project R ⁻¹' Icc lo hi := by
    ext x
    simp only [mem_inter_iff, mem_square, mem_preimage, mem_Icc, Pi.le_def, lo, hi,
      max_le_iff, le_min_iff, square_coord_bounds, forall_and, and_assoc, and_left_comm]
  rw [eq, projected_box_area]
  simp only [hi, lo, widths, overlap]

end SquarePacking.Piercing.Planar
