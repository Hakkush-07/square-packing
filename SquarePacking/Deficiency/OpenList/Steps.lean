module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Jump cost with a free endpoint

A list contains the sampled values in spatial order. The initial zero is
implicit. Closing the path adds the jump to the other exterior zero.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.OpenList

/-- Cost from a given starting point, with no charge at the free end. -/
def steps (f : ℝ → ℝ) (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | y :: p => f |y - x| + steps f y p

def cost (p : List ℝ) := steps Real.sqrt 0 p

def closedCost (p : List ℝ) := cost (p ++ [0])

theorem last_mem (p : List ℝ) (x : ℝ) : p.getLastD x = x ∨ p.getLastD x ∈ p := by
  induction p generalizing x with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    rw [List.getLastD_cons]
    exact Or.inr (List.mem_cons.mpr (ih a))

@[simp] theorem last_snoc (p : List ℝ) (x y : ℝ) : (p ++ [y]).getLastD x = y := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih => rw [List.cons_append, List.getLastD_cons, ih]

theorem steps_append (f : ℝ → ℝ) (x : ℝ) (p q : List ℝ) :
    steps f x (p ++ q) = steps f x p + steps f (p.getLastD x) q := by
  induction p generalizing x with
  | nil => simp [steps]
  | cons a p ih => rw [List.cons_append, steps, steps, List.getLastD_cons, ih, add_assoc]

theorem steps_snoc (f : ℝ → ℝ) (x : ℝ) (p : List ℝ) (y : ℝ) :
    steps f x (p ++ [y]) = steps f x p + f |y - p.getLastD x| := by
  rw [steps_append, steps, steps, add_zero]

theorem steps_reverse (f : ℝ → ℝ) (x y : ℝ) (p : List ℝ) :
    steps f x (p ++ [y]) = steps f y (p.reverse ++ [x]) := by
  induction p generalizing x with
  | nil => simp [steps, abs_sub_comm y x]
  | cons a p ih =>
    rw [List.cons_append, steps, ih, List.reverse_cons, steps_snoc f y _ x,
      last_snoc, abs_sub_comm x a, add_comm]

theorem cost_nonneg (p : List ℝ) : 0 ≤ cost p := by
  induction p using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton p a ih =>
    rw [cost, steps_snoc]
    exact add_nonneg ih (Real.sqrt_nonneg _)

/-- Splitting and reversing discards exactly the joining jump. With an
empty side its last value defaults to the exterior zero. -/
theorem split_exact (p q : List ℝ) :
    closedCost (p ++ q) = cost p + cost q.reverse +
      Real.sqrt |q.reverse.getLastD 0 - p.getLastD 0| := by
  rw [closedCost, cost, List.append_assoc, steps_append, steps_reverse, steps_snoc,
    abs_sub_comm, ← add_assoc]
  rfl

theorem split_le (p q : List ℝ) : cost p + cost q.reverse ≤ closedCost (p ++ q) := by
  rw [split_exact]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

end SquarePacking.Deficiency.OpenList
