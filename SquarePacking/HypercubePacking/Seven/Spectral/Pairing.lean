module

public import SquarePacking.HypercubePacking.Seven.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A scalar lower bound by pairing the columns

We use the isometry in the spectral estimate directly. This avoids a singular
value decomposition. The vector paired with each column has unit norm and the
row identities evaluate the total pairing.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace SquarePacking.HypercubePacking.Seven

private def coef (a : ℝ) := (√(1 / 7) - a) / (1 - a ^ 2)
private def scale (a : ℝ) := √(6 / 7) / √(1 - a ^ 2)

private theorem constants {a : ℝ} (h : 0 < 1 - a ^ 2) :
    (scale a) ^ 2 + 2 * a * coef a + coef a ^ 2 * (1 - a ^ 2) = 1 := by
  unfold scale coef
  rw [div_pow, sq_sqrt h.le, sq_sqrt (by norm_num : (0:ℝ) ≤ 6 / 7)]
  field_simp
  linear_combination 7 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1 / 7)

private def partner (x y : Vec) (m i : Axis) : ℝ :=
  if i = m then scale (x m) * y m else y i - coef (x m) * x i * y m

private theorem partner_unit {x y : Vec} (m : Axis) (h : 0 < 1 - x m ^ 2)
    (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1) (hp : ∑ i, x i * y i = 0) :
    ∑ i, partner x y m i ^ 2 = 1 := by
  let b := coef (x m)
  rw [← sum_erase_add _ _ (mem_univ m)]
  have e : ∑ i ∈ univ.erase m, partner x y m i ^ 2 =
      ∑ i ∈ univ.erase m, (y i ^ 2 - 2 * b * y m * (x i * y i) + (b * y m) ^ 2 * x i ^ 2) := by
    apply sum_congr rfl
    intro i hi
    simp only [partner, ite_eq_right (mem_erase.mp hi).1, b]
    ring
  rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_erase_eq_sub (mem_univ m), sum_erase_eq_sub (mem_univ m),
    sum_erase_eq_sub (mem_univ m), hx, hy, hp]
  simp only [partner, ite_true, b]
  linear_combination y m ^ 2 * constants h

variable {x : Vec} (C : Complement x)

private theorem pairing_at (m : Axis) (h : 0 < 1 - x m ^ 2) :
    (∑ j ∈ C.cols, x m * C.y j m * partner x (C.y j) m m) =
      x m * √(1 - x m ^ 2) * √(6 / 7) := by
  calc
    _ = x m * scale (x m) * ∑ j ∈ C.cols, C.y j m * C.y j m := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [partner, ite_true]
      ring
    _ = _ := by
      rw [C.rows m m, ite_eq_left rfl, ← sq, scale, ← Real.sq_sqrt h.le]
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
      have hs := Real.sqrt_pos.mpr h
      field_simp

private theorem pairing_off {m i : Axis} (hi : i ≠ m) (h : 0 < 1 - x m ^ 2) :
    (∑ j ∈ C.cols, x i * C.y j i * partner x (C.y j) m i) =
      x i - (1 - x m * √(1 / 7)) / (1 - x m ^ 2) * x i ^ 3 := by
  calc
    _ = x i * (∑ j ∈ C.cols, C.y j i * C.y j i) -
        coef (x m) * x i ^ 2 * ∑ j ∈ C.cols, C.y j i * C.y j m := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [partner, ite_eq_right hi]
      ring
    _ = _ := by
      rw [C.rows, C.rows, ite_eq_right hi, ite_eq_left rfl, coef]
      field_simp
      ring

/-- Direct trace bound for the diagonally weighted columns. -/
theorem Complement.pairing (m : Axis) (hm : x m ^ 2 ≤ 5 / 6) :
    traceBound x m ≤ ∑ j ∈ C.cols, √(∑ i, (x i * C.y j i) ^ 2) := by
  have h : 0 < 1 - x m ^ 2 := by linarith
  calc
    _ = ∑ i, ∑ j ∈ C.cols, x i * C.y j i * partner x (C.y j) m i := by
      rw [← sum_erase_add _ _ (mem_univ m), pairing_at C m h, add_comm]
      exact congrArg (_ + ·) (sum_congr rfl fun i hi =>
        (pairing_off C (mem_erase.mp hi).1 h).symm)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j hj
      have h₁ := sum_mul_le_sqrt_mul_sqrt univ (fun i => x i * C.y j i) (partner x (C.y j) m)
      rwa [partner_unit m h C.norm (C.unit j hj) (C.perp j hj), sqrt_one, mul_one] at h₁

end SquarePacking.HypercubePacking.Seven
