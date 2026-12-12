module

public import SquarePacking.CubePacking.Geometry.WallMatrix

/-! # The wall inequality at spacing 0.708

For the eleven marks the coefficient is twice the spacing, or 1.416.
The bound √2 ≥ 1.413 leaves enough room after the tangential loss.
-/

@[expose] public section
noncomputable section

open SquarePacking.CubePacking.TwentyTwo

namespace SquarePacking.Piercing.Eleven

theorem wall_bound_708 {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) :
    let a := |R 0 l|
    let b := |R 1 l|
    let x := |R 2 j|
    let y := |R 2 k|
    (a ^ 2 + b ^ 2) * margin R 0 + a * b * (0.708 : ℝ) ≤
      a / 2 + b * (x + y) / 2 - b * (0.708 : ℝ) * x * y := by
  have hr₀ : (1.413 : ℝ) ≤ rootTwo := by
    apply (sq_le_sq₀ (by norm_num) root_pos.le).mp
    rw [root_sq]
    norm_num
  have slack : (1.416 : ℝ) + 9 / 16 * (1.416 - 1) ≤ 4 * (rootTwo - 1) := by
    linarith only [hr₀]
  have h := wall_bound_of_bounds (C := 1.416) (by norm_num [Set.mem_Icc]) slack hr hjk hkl hlj
  rwa [show (1.416 : ℝ) / 2 = 0.708 by norm_num] at h

end SquarePacking.Piercing.Eleven
