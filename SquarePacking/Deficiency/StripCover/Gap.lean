module

public import SquarePacking.Deficiency.StripCover.Face
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing nominal faces without assigning a hole to a tile pair

Move a nominal height by at most 3ε to enter the retained overlap.
The cost in horizontal distance is proportional to the two slopes,
regardless of the size of that overlap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

variable {L R : UnitSquare} {X Y Z m ε y : ℝ}

private theorem trim_height (pe : 0 < ε) (width : |Y - Z| + 6 * ε ≤ 1)
    (left : |y - Y| ≤ 1 / 2) (right : |y - Z| ≤ 1 / 2) :
    ∃ t, |t - y| ≤ 3 * ε ∧ |t - Y| ≤ 1 / 2 - 3 * ε ∧ |t - Z| ≤ 1 / 2 - 3 * ε := by
  obtain ⟨a, b⟩ := abs_le.mp left
  obtain ⟨c, d⟩ := abs_le.mp right
  obtain ⟨l, r⟩ := abs_le.mp (le_sub_iff_add_le.mpr width)
  refine ⟨max (y - 3 * ε) (max (Y - 1 / 2 + 3 * ε) (Z - 1 / 2 + 3 * ε)), ?_⟩
  simp only [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, max_le_iff, le_max_iff]
  grind

private theorem true_order (A : Facing L 1 X Y m ε) (B : Facing R (-1) X Z m ε)
    (sm : m ≤ 1 / 4) (pe : 0 < ε) (dis : Disjoint L.openTile R.openTile)
    (hl : |y - Y| ≤ 1 / 2 - 3 * ε) (hr : |y - Z| ≤ 1 / 2 - 3 * ε) :
    abscissa L 1 y ≤ abscissa R (-1) y := by
  by_contra! rev
  let x := (abscissa L 1 y + abscissa R (-1) y) / 2
  obtain ⟨al, ar⟩ := abs_le.mp (A.location hl)
  obtain ⟨bl, br⟩ := abs_le.mp (B.location hr)
  refine disjoint_left.mp dis (show (x, y) ∈ L.openTile from ?_) ?_
  · apply A.interior (.inl rfl) sm pe hl
    · unfold x; linarith
    rw [abs_le]; unfold x; constructor <;> linarith
  · apply B.interior (.inr rfl) sm pe hr
    · unfold x; linarith
    rw [abs_le]; unfold x; constructor <;> linarith

private theorem face_error {q : UnitSquare} {σ t : ℝ} (F : Facing q σ X Y m ε)
    (ht : |t - y| ≤ 3 * ε) :
    |faceX q σ + (Y - y) * slope q - abscissa q σ t| ≤ 4 * ε * |slope q| := by
  rw [abscissa, show faceX q σ + (Y - y) * slope q -
    (faceX q σ + (faceY q σ - t) * slope q) =
    (Y - faceY q σ + (t - y)) * slope q by ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (abs_add_le ..).trans
  rw [abs_sub_comm Y]
  linarith [F.height]

/-- At every nominal overlap, including the full one at zero offset,
the two projected abscissas are ordered up to a slope-weighted error. -/
theorem face_order (A : Facing L 1 X Y m ε) (B : Facing R (-1) X Z m ε)
    (sm : m ≤ 1 / 4) (pe : 0 < ε) (dis : Disjoint L.openTile R.openTile)
    (width : |Y - Z| + 6 * ε ≤ 1) (hl : |y - Y| ≤ 1 / 2) (hr : |y - Z| ≤ 1 / 2) :
    faceX L 1 + (Y - y) * slope L ≤ faceX R (-1) + (Z - y) * slope R +
      4 * ε * (|slope L| + |slope R|) := by
  obtain ⟨t, ht, l, r⟩ := trim_height pe width hl hr
  linarith only [true_order A B sm pe dis l r, (abs_le.mp (face_error A ht)).2,
    (abs_le.mp (face_error B ht)).1]

end SquarePacking.Deficiency.StripCover
