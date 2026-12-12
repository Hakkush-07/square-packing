module

public import SquarePacking.HypercubePacking.Seven.Frame
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The two scalar tests on a seven-coordinate simplex

The C++ calculation uses sorted squared coordinates. The equivalent
inequalities here use the nonnegative square roots in decreasing order.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace SquarePacking.HypercubePacking.Seven

abbrev Axis := Fin 7
abbrev Vec := Axis → ℝ

/-- Off-diagonal kernel in the quadratic estimate. -/
def kernel (x : Vec) (i k : Axis) : ℝ :=
  if i = k then 0 else √(x i ^ 2 + x k ^ 2)

def quadratic (x : Vec) : ℝ := ∑ i, ∑ k, kernel x i k * x i * x k

/-- The unmarked unordered pairs. Marking either order removes both directions. -/
def residual (x : Vec) (M : Finset (Axis × Axis)) : ℝ :=
  (∑ i, ∑ k, if i = k ∨ (i, k) ∈ M ∨ (k, i) ∈ M then 0 else x i ^ 2 * x k ^ 2) / 2

def traceBound (x : Vec) (m : Axis) : ℝ :=
  x m * √(1 - x m ^ 2) * √(6 / 7) +
    ∑ i ∈ univ.erase m, (x i - (1 - x m * √(1 / 7)) / (1 - x m ^ 2) * x i ^ 3)

/-- The simplex check may certify either scalar inequality. Its spectral
test uses the smallest possible residual after at most six pairs are marked. -/
def SimplexTest : Prop :=
  ∀ x : Vec, (∀ i, 0 ≤ x i) → (∑ i, x i ^ 2) = 1 →
    Antitone x → x 0 ^ 2 ≤ 5 / 6 →
    ∀ M : Finset (Axis × Axis), M.card ≤ 6 →
      2 * ((∑ i, x i) - 1) ≤ √2 * traceBound x 0 + residual x M ∨
      2 * (1011 / 1000) * ((∑ i, x i) - 1) ≤ quadratic x

/-- The other columns after reflecting rows to make the chosen column x nonnegative. -/
structure Complement (x : Vec) where
  y : Axis → Vec
  cols : Finset Axis
  count : cols.card ≤ 6
  nonneg : ∀ i, 0 ≤ x i
  norm : ∑ i, x i ^ 2 = 1
  unit : ∀ j ∈ cols, ∑ i, y j i ^ 2 = 1
  perp : ∀ j ∈ cols, ∑ i, x i * y j i = 0
  rows : ∀ i k, ∑ j ∈ cols, y j i * y j k = (if i = k then 1 else 0) - x i * x k

variable {x : Vec} (C : Complement x)

def Complement.loss : ℝ := ∑ j ∈ C.cols, ∑ i, x i * |C.y j i|

/-- Pairing a column with the remaining columns is unaffected by row signs. -/
theorem complement_exists {U : Axis → Vec} (ho : Orthogonal U) (j : Axis) :
    ∃ C : Complement (fun i => |U i j|), score U j = 2 * (∑ i, |U i j|) - 1 - C.loss := by
  let s (i : Axis) : ℝ := if U i j < 0 then -1 else 1
  have hs (i) : |s i| = 1 := by unfold s; split <;> norm_num
  have hs' (i) : s i * U i j = |U i j| := by
    unfold s
    split
    · rename_i h; rw [abs_of_neg h, neg_one_mul]
    · rename_i h; rw [abs_of_nonneg (le_of_not_gt h), one_mul]
  have hsq (i) : s i ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  let C : Complement (fun i => |U i j|) := {
    y := fun k i => s i * U i k
    cols := univ.erase j
    count := by simp [Finset.card_erase_of_mem, Axis]
    nonneg := fun i => abs_nonneg _
    norm := by simp only [sq_abs, ho.col_sq]
    unit := by
      intro k _
      simp only [mul_pow, hsq, one_mul, ho.col_sq]
    perp := by
      intro k hk
      have hj := (mem_erase.mp hk).1.symm
      convert (ho.cols j k).trans (ite_eq_right hj) using 1
      apply sum_congr rfl
      intro i _
      rw [← hs']
      linear_combination U i j * U i k * hsq i
    rows := by
      intro i k
      rw [sum_erase_eq_sub (mem_univ j), hs', hs']
      congr 1
      calc
        _ = (s i * s k) * ∑ l, U i l * U k l := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by
          rw [ho i k]
          split
          · subst k; rw [mul_one, ← sq, hsq]
          · rw [mul_zero]
  }
  refine ⟨C, ?_⟩
  unfold Complement.loss
  simp only [C, abs_mul, hs, one_mul]
  rw [sum_comm (s := univ.erase j), score, ← ho.col_sq j, mul_sum, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_erase_eq_sub (mem_univ j), width, ← sq_abs (U i j)]
  ring

end SquarePacking.HypercubePacking.Seven
