module

public import SquarePacking.Piercing.Planar.Frame
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination

/-! # Projecting the sides of a triangle in a rotating frame

Orient every side from vertex j+1 to vertex j. Complex arguments give
a phase for each of these vectors. The signed projections then telescope,
and their absolute values are the spans used in the overlap formula.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking Real

def rotation (θ : ℝ) : Frame :=
  .ofCosSin (cos θ) (sin θ) (cos_sq_add_sin_sq θ)

variable (v : Fin 3 → Point 2)

def sideLength (j : Fin 3) :=
  √((v j 0 - v (j + 1) 0) ^ 2 + (v j 1 - v (j + 1) 1) ^ 2)

def complexSide (j : Fin 3) : ℂ :=
  ⟨v j 0 - v (j + 1) 0, v j 1 - v (j + 1) 1⟩

def direction (j : Fin 3) : ℝ := Complex.arg (complexSide v j)

theorem sideLength_nonneg (j : Fin 3) : 0 ≤ sideLength v j := sqrt_nonneg _

theorem sideLength_sq (j : Fin 3) :
    sideLength v j ^ 2 = (v j 0 - v (j + 1) 0) ^ 2 + (v j 1 - v (j + 1) 1) ^ 2 :=
  sq_sqrt (by positivity)

private theorem components (j : Fin 3) :
    sideLength v j * cos (direction v j) = v j 0 - v (j + 1) 0 ∧
    sideLength v j * sin (direction v j) = v j 1 - v (j + 1) 1 := by
  have hn : sideLength v j = ‖complexSide v j‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, sideLength, sq, sq]
    rfl
  rw [hn]
  exact ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

theorem side_x (θ : ℝ) (j : Fin 3) :
    project (rotation θ) (v j) 0 - project (rotation θ) (v (j + 1)) 0 =
      sideLength v j * cos (θ + direction v j) := by
  change (cos θ * v j 0 - sin θ * v j 1) -
    (cos θ * v (j + 1) 0 - sin θ * v (j + 1) 1) = _
  rw [cos_add]
  obtain ⟨hx, hy⟩ := components v j
  linear_combination -cos θ * hx + sin θ * hy

theorem side_y (θ : ℝ) (j : Fin 3) :
    project (rotation θ) (v j) 1 - project (rotation θ) (v (j + 1)) 1 =
      sideLength v j * sin (θ + direction v j) := by
  change (sin θ * v j 0 + cos θ * v j 1) -
    (sin θ * v (j + 1) 0 + cos θ * v (j + 1) 1) = _
  rw [sin_add]
  obtain ⟨hx, hy⟩ := components v j
  linear_combination -sin θ * hx - cos θ * hy

theorem side_closed (θ : ℝ) : ∑ i, sideLength v i * cos (θ + direction v i) = 0 := by
  simp only [← side_x, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr
    (Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) fun j => project (rotation θ) (v j) 0).symm

theorem side_u (θ : ℝ) (j : Fin 3) :
    |project (rotation θ) (v j) 0 - project (rotation θ) (v (j + 1)) 0| =
      sideLength v j * |cos (θ + direction v j)| := by
  rw [side_x, abs_mul, abs_of_nonneg (sideLength_nonneg v j)]

theorem side_v (θ : ℝ) (j : Fin 3) :
    |project (rotation θ) (v j) 1 - project (rotation θ) (v (j + 1)) 1| =
      sideLength v j * |sin (θ + direction v j)| := by
  rw [side_y, abs_mul, abs_of_nonneg (sideLength_nonneg v j)]

end SquarePacking.Piercing.Planar
