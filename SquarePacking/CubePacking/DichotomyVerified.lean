module

public import SquarePacking.CubePacking.DichotomyGrid

/-! # Kernel evaluation of the finite orientation certificate -/

@[expose] public section

namespace SquarePacking.CubePacking.Dichotomy.Box

private theorem cover_of_children {depth : ℕ} {q : Box}
    (h₁ : cover depth (q.child false false) = true) (h₂ : cover depth (q.child false true) = true)
    (h₃ : cover depth (q.child true false) = true) (h₄ : cover depth (q.child true true) = true) :
    cover (depth + 1) q = true := by
  simp [cover, h₁, h₂, h₃, h₄]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
-- Exhaustively checking the integer inequalities in all boxes exceeds the default budget.
/-- The subdivision covers the full orientation domain. The first five levels are
split into separate kernel reductions to keep the memory cost of replay bounded. -/
theorem covered : cover 12 root = true := by
  iterate 5 all_goals apply cover_of_children
  all_goals decide +kernel

end SquarePacking.CubePacking.Dichotomy.Box
