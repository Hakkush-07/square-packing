module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Orthogonal frames and the column bound for a cube of side two -/

@[expose] public section
noncomputable section

namespace SquarePacking.HypercubePacking.Seven

variable {d : ℕ}

/-- The rows of the frame are orthonormal. -/
def Orthogonal (U : Fin d → Fin d → ℝ) : Prop :=
  ∀ i k, ∑ j, U i j * U k j = if i = k then 1 else 0

/-- Extent of the unit cube along ambient axis i. -/
def width (U : Fin d → Fin d → ℝ) (i : Fin d) := ∑ j, |U i j|

/-- Twice the bound on the displacement of the centre along intrinsic axis j. -/
def score (U : Fin d → Fin d → ℝ) (j : Fin d) := ∑ i, |U i j| * (2 - width U i)

variable {U : Fin d → Fin d → ℝ}

theorem Orthogonal.cols (h : Orthogonal U) (j k : Fin d) :
    ∑ i, U i j * U i k = if j = k then 1 else 0 := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of U
  have hr : M * M.transpose = 1 := by
    ext i l
    simpa [Matrix.mul_apply, Matrix.one_apply, M] using h i l
  have hc := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp
    ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr hr)
  simpa [Matrix.mul_apply, Matrix.one_apply, M] using congrFun (congrFun hc j) k

theorem Orthogonal.row_sq (h : Orthogonal U) (i : Fin d) : ∑ j, U i j ^ 2 = 1 := by
  simpa [sq] using h i i

theorem Orthogonal.col_sq (h : Orthogonal U) (j : Fin d) : ∑ i, U i j ^ 2 = 1 := by
  simpa [sq] using h.cols j j

end SquarePacking.HypercubePacking.Seven
