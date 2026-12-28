module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameEdges
import Mathlib.Tactic.Ring

/-! # Diagonal Fourier estimate for a clean rectangle in the high frame -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Fourier

variable {ι : Type*} [Fintype ι] {q : ι → UnitSquare} {H : Finset ι} {a b j k v : ℝ}
    {p r s t : ι}

/-- The four corner tiles are specified by incidence only. In particular
the estimate has no hypothesis about the decomposition of the integral,
no separate error hypothesis on the four edges and no minimum side length. -/
theorem CleanFrame.estimate (f : CleanFrame q H a b j k)
    (low : ∀ i ∉ H, |(q i).angle| ≤ v)
    (bl : (a, j) ∈ (q p).openTile) (br : (b, j) ∈ (q r).openTile)
    (tl : (a, k) ∈ (q s).openTile) (tr : (b, k) ∈ (q t).openTile) :
    let Q := Icc a b ×ˢ Icc j k
    ‖xPhase (q s) - xPhase (q p)‖ * ‖yPhase (q r) - yPhase (q p)‖ ≤
      4 * Real.pi * edgeLength q a b j k +
      (2 * Real.pi) ^ 2 * ((volume (frameHoles q Q)).toReal +
        64 * v ^ 2 * (lowTiles q H Q).card) := by
  classical
  intro Q
  have hp := f.row (.inl rfl) a (left_mem_Icc.mpr f.ab) p bl
  have hr := f.row (.inl rfl) b (right_mem_Icc.mpr f.ab) r br
  have hs := f.row (.inr rfl) a (left_mem_Icc.mpr f.ab) s tl
  have ht := f.row (.inr rfl) b (right_mem_Icc.mpr f.ab) t tr
  have cut := f.high_moment hp hr hs ht bl br tl tr
  have split := f.partition
  dsimp only at split
  rw [cut] at split
  have fin : volume (frameHoles q Q) ≠ ∞ :=
    ((measure_mono (show frameHoles q Q ⊆ Q from sdiff_subset)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have tilt (i) (hi : i ∈ lowTiles q H Q) : |(q i).angle| ≤ v :=
    low i (Finset.mem_filter.mp hi).2.1
  apply (corner_bound _ q tilt fin f.ab f.jk
    (xPhase (q p)) (xPhase (q r)) (xPhase (q s)) (xPhase (q t))
    (yPhase (q p)) (yPhase (q s)) (yPhase (q r)) (yPhase (q t))
    (norm_gridPhase _) (norm_gridPhase _) (norm_gridPhase _) split).trans
  apply add_le_add _ le_rfl
  rw [← f.row_phase (.inl rfl) bl br,← f.row_phase (.inr rfl) tl tr,
    ← f.column_phase (.inl rfl) bl tl,← f.column_phase (.inr rfl) br tr]
  have length (line : ℝ → Point) (c d) : ‖chordMoment (edgeHoles q line c d)‖ ≤
      2 * Real.pi * (volume (edgeHoles q line c d)).toReal :=
    hole_length (a := c) (b := d) sdiff_subset
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (add_le_add (length _ _ _) (length _ _ _)) (length _ _ _)) (length _ _ _))
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
  unfold edgeLength
  ring

end SquarePacking.WastedSpace.SharpWaste.Gap
