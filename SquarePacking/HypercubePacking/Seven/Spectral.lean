module

public import SquarePacking.HypercubePacking.Seven.Spectral.Pairing
import SquarePacking.HypercubePacking.Seven.Spectral.Correction
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The spectral lower bound with the unmarked products

Choose one pair for each column and take their union. Off the diagonal,
the row identity turns the sum of the negative products over all columns
into the product of two squared coordinates.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace SquarePacking.HypercubePacking.Seven

variable {x : Vec} (C : Complement x)

private theorem column_mass (j : Axis) :
    (∑ i, |x i * C.y j i|) = ∑ i, x i * |C.y j i| := by
  refine sum_congr rfl fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (C.nonneg i)]

private theorem column_bound (j : Axis) (hj : j ∈ C.cols) :
    ∑ i, |x i * C.y j i| ≤ 1 := by
  rw [column_mass]
  have h := sum_mul_le_sqrt_mul_sqrt univ x (fun i => |C.y j i|)
  simpa only [sq_abs, C.norm, C.unit j hj, sqrt_one, one_mul] using h

private theorem residual_sum (M : Finset (Axis × Axis)) :
    (∑ j ∈ C.cols, ∑ i, ∑ k, if i = k ∨ (i, k) ∈ M ∨ (k, i) ∈ M then 0
      else -(x i * C.y j i * (x k * C.y j k))) = 2 * residual x M := by
  rw [residual, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), sum_comm (s := C.cols)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := C.cols)]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : i = k ∨ (i, k) ∈ M ∨ (k, i) ∈ M
  · simp [h]
  have hik : i ≠ k := fun he => h (.inl he)
  simp only [ite_eq_right h]
  calc
    _ = -(x i * x k) * ∑ j ∈ C.cols, C.y j i * C.y j k := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [C.rows, ite_eq_right hik]; ring

/-- The trace bound gains the sum of the products left after marking at
most six unordered pairs. Marking a pair twice cannot reduce the gain. -/
theorem Complement.spectral (m : Axis) (hm : x m ^ 2 ≤ 5 / 6) :
    ∃ M : Finset (Axis × Axis), M.card ≤ 6 ∧ √2 * traceBound x m + residual x M ≤ C.loss := by
  have h (j : Axis) (hj : j ∈ C.cols) :=
    column_correction (fun i => x i * C.y j i) (C.perp j hj) (column_bound C j hj)
  choose! mark hmark using h
  let M := C.cols.image mark
  refine ⟨M, card_image_le.trans C.count, ?_⟩
  have hmem (j : Axis) (hj : j ∈ C.cols) : mark j ∈ M := mem_image_of_mem _ hj
  have bound (j : Axis) (hj : j ∈ C.cols) :=
    hmark j hj (fun i k => (i, k) ∈ M ∨ (k, i) ∈ M) (.inl (hmem j hj)) (.inr (hmem j hj))
  have total := sum_le_sum bound
  simp only [residual_sum, ← mul_sum, sum_sub_distrib, column_mass] at total
  have lower := mul_le_mul_of_nonneg_left (C.pairing m hm) (sqrt_nonneg 2)
  unfold Complement.loss
  linarith only [total, lower]

end SquarePacking.HypercubePacking.Seven
