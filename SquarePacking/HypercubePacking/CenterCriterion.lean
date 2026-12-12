module

public import SquarePacking.HypercubePacking.WallFrame
import Mathlib.Tactic.Linarith

/-! # From the widths of a tile to the centre of its container

The common ball in arbitrary dimension and the side-two theorem through
dimension seven use the same geometric inequality with different bounds
on the weighted sum of available displacements.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.HypercubePacking.UnitCube

variable {d : ℕ} {L : ℝ} (q : UnitCube d)

theorem width_le_side (hq : q.closedTile ⊆ container d L) (i : Fin d) :
    ∑ k, |q.heightRow i k| ≤ L := by
  obtain ⟨ha, hb⟩ := q.height_center_bounds hq i
  linarith

/-- A column bound controls displacement along one intrinsic axis of the tile. -/
theorem abs_coord_center_of_column (hq : q.closedTile ⊆ container d L) (j : Fin d)
    {b : ℝ} (h : ∑ i, |q.heightRow i j| * (L - ∑ k, |q.heightRow i k|) ≤ b) :
    |q.coord (fun _ => L / 2) j| ≤ b / 2 := by
  rw [coord, frame_apply_eq_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, |q.heightRow i j| * (L - ∑ k, |q.heightRow i k|) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, Pi.sub_apply, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      obtain ⟨ha, hb⟩ := q.height_center_bounds hq i
      rw [abs_le]
      constructor <;> linarith
    _ ≤ b / 2 := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right h (by norm_num)

end SquarePacking.HypercubePacking.UnitCube
