module

public import SquarePacking.HypercubePacking.Seven.Quadratic.Allocation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Defect in the six-coordinate pair estimate

Allocate to the coordinates exceeding their share of the Euclidean norm.
Keeping a nonnegative scale throughout avoids division by a possibly zero
weight when applying the estimate to a row of a balanced vector.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.Seven

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The total excess over the probability allocation is controlled by pairs. -/
theorem excess_le (test : AllocationTest) (l u : ι → ℝ)
    (hcard : Fintype.card ι ≤ 6) (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1)
    (hu : ∀ i, 0 ≤ u i) :
    (∑ i, max (u i - Real.sqrt (∑ j, u j ^ 2) * l i) 0) ≤
      pairSum l u + 77 / 10000 * Real.sqrt (∑ i, u i ^ 2) := by
  let s := Real.sqrt (∑ j, u j ^ 2)
  let p := fun i => s * l i < u i
  have hsum : (∑ i, if p i then l i else 0) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) hl1.le
    intro i _
    split
    · exact le_rfl
    · exact hl i
  have split_term (i) : max (u i - s * l i) 0 =
      (if p i then u i else 0) - s * (if p i then l i else 0) := by
    by_cases h : s * l i < u i
    · simp [p, h, max_eq_left (sub_nonneg.mpr h.le)]
    · simp [p, h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  change (∑ i, max (u i - s * l i) 0) ≤ pairSum l u + 77 / 10000 * s
  simp_rw [split_term, sum_sub_distrib, ← mul_sum]
  have h := allocation_on test l u hcard hl hl1 hu p
  linarith only [h, mul_le_mul_of_nonneg_left hsum (show 0 ≤ s from Real.sqrt_nonneg _)]

/-- Increasing the first coordinate of a two-dimensional vector increases
its norm by at most the positive part of the change. -/
private theorem radial_excess {a l u s w : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hw : 0 ≤ w) :
    Real.sqrt (a ^ 2 * u ^ 2 + l ^ 2 * w ^ 2) ≤
      l * Real.sqrt (a ^ 2 * s ^ 2 + w ^ 2) + a * max (u - s * l) 0 := by
  let d := max (u - s * l) 0
  have hd : 0 ≤ d := le_max_right _ _
  have h : u ≤ s * l + d := by linarith only [show u - s * l ≤ d from le_max_left _ _]
  have hs : a * s ≤ Real.sqrt (a ^ 2 * s ^ 2 + w ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact le_add_of_nonneg_right (pow_nonneg hw 2)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg
    (mul_nonneg hl (Real.sqrt_nonneg _)) (mul_nonneg ha hd))).mp
  rw [Real.sq_sqrt (by positivity), add_sq, mul_pow l, Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h 2) (sq_nonneg a),
    mul_le_mul_of_nonneg_right hs (mul_nonneg (mul_nonneg ha hl) hd)]

/-- The scaled defect estimate applies even if the row weight a vanishes. -/
theorem defect_scaled (test : AllocationTest) (l u : ι → ℝ)
    (hcard : Fintype.card ι ≤ 6) (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1)
    (hu : ∀ i, 0 ≤ u i) {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) :
    (∑ i, Real.sqrt (a ^ 2 * u i ^ 2 + l i ^ 2 * w ^ 2)) ≤
      Real.sqrt (a ^ 2 * (∑ i, u i ^ 2) + w ^ 2) +
        a * (pairSum l u + 77 / 10000 * Real.sqrt (∑ i, u i ^ 2)) := by
  let s := Real.sqrt (∑ i, u i ^ 2)
  have hs : s ^ 2 = ∑ i, u i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have h := sum_le_sum (s := univ) fun i _ => radial_excess (s := s) ha (hl i) (hu i) hw
  rw [sum_add_distrib, ← sum_mul, hl1, one_mul, hs, ← mul_sum] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (excess_le test l u hcard hl hl1 hu) ha))

/-- The unit-scale defect estimate for an extra coordinate of length w. -/
theorem defect (test : AllocationTest) (l u : ι → ℝ)
    (hcard : Fintype.card ι ≤ 6) (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1)
    (hu : ∀ i, 0 ≤ u i) {w : ℝ} (hw : 0 ≤ w) :
    (∑ i, Real.sqrt (u i ^ 2 + l i ^ 2 * w ^ 2)) ≤
      Real.sqrt ((∑ i, u i ^ 2) + w ^ 2) + pairSum l u +
        77 / 10000 * Real.sqrt (∑ i, u i ^ 2) := by
  simpa only [one_pow, one_mul, add_assoc] using
    defect_scaled test l u hcard hl hl1 hu zero_le_one hw

end SquarePacking.HypercubePacking.Seven
