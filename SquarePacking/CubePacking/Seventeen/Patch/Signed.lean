module

public import SquarePacking.CubePacking.Seventeen.Patch.Window

/-! # Permuting and reflecting the three intrinsic axes -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen.Patch

open TwentyTwo Nineteen

def signed (R : Mat) (j k l : Axis) (e f g : ℝ) : Mat :=
  fun i => ![e * R i j, f * R i k, g * R i l]

variable {R : Mat} {j k l : Axis} {e f g : ℝ}

theorem signed_frame (hr : IsFrame R) (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j)
    (he : |e| = 1) (hf : |f| = 1) (hg : |g| = 1) : IsFrame (signed R j k l e f g) := by
  have unit {u : ℝ} (a : |u| = 1) (b c : ℝ) : (u * b) * (u * c) = b * c := by
    rw [mul_mul_mul_comm, ← pow_two, ← sq_abs, a]
    ring
  apply frame_of_rows
  intro i t
  have hs := hr.rows i t
  rw [sum_three hjk hkl hlj] at hs
  simpa [signed, Fin.sum_univ_three, unit he, unit hf, unit hg] using hs

theorem signed_width (i : Axis) (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j)
    (he : |e| = 1) (hf : |f| = 1) (hg : |g| = 1) :
    width (signed R j k l e f g) i = width R i := by
  rw [width, width, Fin.sum_univ_three, sum_three hjk hkl hlj]
  simp [signed, abs_mul, he, hf, hg]

end SquarePacking.CubePacking.Seventeen.Patch
