module

public import SquarePacking.Piercing.Planar.Charge
public import SquarePacking.Piercing.Planar.Overlap

/-! # Scalar bounds for a triangular face

Here x = c² − 1, where c is the longest side, and A is the area.
H is the area of the isosceles triangle with other sides both one.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Real

def G (x : ℝ) := g (√(1 + x))
def F (A : ℝ) := (max (1 - √(2 * A)) 0) ^ 2
def H (x : ℝ) := √((1 + x) * (3 - x)) / 4
def J (A : ℝ) := A - 2 * F A

def B (x A : ℝ) := A + 2 * g 1 + ((3 - x) / 2 - 8 * A ^ 2 / (1 + x)) / π
def lower (x A : ℝ) := B x A - G x
def upperBranch (x A : ℝ) := B x A + G x - 2 * F A
def E (x : ℝ) := 0.10 + 0.25 * x
def D (x : ℝ) := min (0.31 + 0.28 * x) 0.45

variable {x : ℝ}

theorem H_pos (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 < H x := by
  have : 0 < 3 - x := by linarith
  unfold H
  positivity

theorem H_sq (hx : 0 ≤ x) (hx' : x ≤ 1) : H x ^ 2 = (1 + x) * (3 - x) / 16 := by
  rw [H, div_pow, sq_sqrt (mul_nonneg (by linarith) (by linarith))]
  norm_num

theorem B_at_H (hx : 0 ≤ x) (hx' : x ≤ 1) : B x (H x) = H x + 2 * g 1 := by
  rw [B, H_sq hx hx', show 8 * ((1 + x) * (3 - x) / 16) / (1 + x) = (3 - x) / 2 by
    field_simp
    ring]
  ring

end SquarePacking.Piercing.Planar
