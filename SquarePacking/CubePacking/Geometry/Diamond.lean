module

public import SquarePacking.CubePacking.Geometry.FourPoints

/-! # A diamond of four edge midpoints on a face -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.TwentyTwo

private def turn : Mat :=
  ![![1, 0, 0], ![0, -halfDiagonal, -halfDiagonal], ![0, -halfDiagonal, halfDiagonal]]

private theorem turn_frame : IsFrame turn := by
  apply frame_of_rows
  intro i j
  fin_cases i <;> fin_cases j <;> simp [turn, Fin.sum_univ_three] <;> nlinarith only [half_sq]

private theorem turn_mul {R : Mat} (hr : IsFrame R) : IsFrame (turn * R) := by
  unfold IsFrame at hr ⊢
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, hr, Matrix.one_mul]
  exact turn_frame

private theorem turn_width (R : Mat) : width (turn * R) 0 = width R 0 := by
  unfold width
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change ∑ k, turn 0 k * R k j = R 0 j
  simp [turn, Fin.sum_univ_three]

private theorem turn_inside {R : Mat} {u p q : ℝ} (h : Inside (turn * R) u p q) :
    Inside R u (-halfDiagonal * (p + q)) (-halfDiagonal * (p - q)) := by
  intro j
  have he := h j
  convert he using 2
  change _ = (∑ k, turn 0 k * R k j) * u + (∑ k, turn 1 k * R k j) * p + (∑ k, turn 2 k * R k j) * q
  simp [turn, Fin.sum_univ_three]; ring

/-- The four edge midpoints on the near face. -/
theorem diamond_edges {R : Mat} (hr : IsFrame R) {x y z : ℝ}
    (hux : 0 ≤ x - 1 / 2) (hud : x - 1 / 2 ≤ margin R 0) (hz : 0 ≤ z) (hzy : z ≤ y)
    (hyz : y + z ≤ 1 / 2) :
    Inside R (x - 1 / 2) (y - 1 / 2) z ∨ Inside R (x - 1 / 2) y (z + 1 / 2) ∨
    Inside R (x - 1 / 2) y (z - 1 / 2) ∨ Inside R (x - 1 / 2) (y + 1 / 2) z := by
  let p := halfDiagonal * (1 / 2 - y - z)
  let q := halfDiagonal * (1 / 2 - y + z)
  have hp : 0 ≤ p := mul_nonneg half_pos.le (by linarith)
  have hq : 0 ≤ q := mul_nonneg half_pos.le (by linarith)
  have hph : p ≤ halfDiagonal / 2 := by
    dsimp [p]; nlinarith only [mul_nonneg half_pos.le (show 0 ≤ y + z by linarith)]
  have hqh : q ≤ halfDiagonal / 2 := by
    dsimp [q]; nlinarith only [mul_nonneg half_pos.le (sub_nonneg.mpr hzy)]
  have hh := four_points (turn_mul hr) hux (by simpa [margin, turn_width] using hud) hp hph hq hqh
  have hy := congrArg (fun t : ℝ => y * t) half_sq
  have hz' := congrArg (fun t : ℝ => z * t) half_sq
  rcases hh with h | h | h | h
  · left
    convert turn_inside h using 1 <;> dsimp [p, q] <;> nlinarith only [half_sq, hy, hz']
  · right; left
    convert turn_inside h using 1 <;> dsimp [p, q] <;> nlinarith only [half_sq, hy, hz']
  · right; right; left
    convert turn_inside h using 1 <;> dsimp [p, q] <;> nlinarith only [half_sq, hy, hz']
  · right; right; right
    convert turn_inside h using 1 <;> dsimp [p, q] <;> nlinarith only [half_sq, hy, hz']

end SquarePacking.CubePacking.TwentyTwo
