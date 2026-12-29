module

public import SquarePacking.Deficiency.ColumnPitch.Room
public import SquarePacking.Deficiency.ColumnPitch.Tilts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sum the pitch errors and the costs of translating the array -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

namespace Band

variable {n k : ℕ} {P : Packing (Fin n) k k} (D : Band P)

theorem gap_bound {j : ℕ} (hj : j < k) :
    D.shortfall j ≤ 2 * area P (j + 1 / 2) D.l D.u + D.B * D.τ j := by
  refine add_le_add le_rfl (le_trans ?_
    (mul_le_mul_of_nonneg_right (D.sum j hj) (D.column hj).nn))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) (D.angle _ hj i hi)
    (P.tile i).inclination_nonneg (add_nonneg (abs_nonneg _) (P.tile i).inclination_nonneg)

theorem shortfall_sum :
    (∑ j ∈ Finset.range k, D.shortfall j) ≤
      2 * holeArea P (Icc D.l D.u) + D.B * D.total := by
  have le := Finset.sum_le_sum (s := Finset.range k) fun _ h =>
    D.gap_bound (Finset.mem_range.mp h)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at le
  exact le.trans (add_le_add (mul_le_mul_of_nonneg_left (area_sum P D.l D.u) zero_le_two) le_rfl)

def costBound :=
  2 * holeArea P (Icc D.l D.u) + (D.B + 10 * D.m) * D.total + 2 * D.variation + D.energy

theorem cost_sum : (∑ j ∈ Finset.range k, D.cost j) ≤ D.costBound := by
  have eq (j) : D.cost j =
      D.shortfall j + 2 * D.d j + D.τ j ^ 2 + 10 * D.m * D.τ j := by
    unfold cost pitchError drift
    ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  unfold costBound
  have b := D.shortfall_sum
  unfold total at b
  unfold total variation energy
  linarith only [b]

theorem tilt_sum :
    (∑ j ∈ Finset.range k, D.tiltError j) = D.variation + D.energy :=
  Finset.sum_add_distrib

private theorem pad_sum (k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k + 1), pad k f j) = ∑ j ∈ Finset.range k, f j := by
  rw [Finset.sum_range_succ', pad_left, add_zero]
  exact Finset.sum_congr rfl fun _ hi => pad_eq (Finset.mem_range.mp hi) f

private theorem pad_next (k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k + 1), pad k f (j + 1)) = ∑ j ∈ Finset.range k, f j := by
  rw [Finset.sum_range_succ, pad_right, add_zero]
  exact Finset.sum_congr rfl fun _ hi => pad_eq (Finset.mem_range.mp hi) f

def reserve (ζ : ℝ) := (k + 1 : ℝ) * ζ + 2 * D.costBound

theorem allowance_sum (ζ : ℝ) :
    (∑ i ∈ Finset.range (k + 1), D.allowance ζ i) ≤ D.reserve ζ := by
  unfold allowance reserve
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, pad_sum, pad_next,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
  linarith only [D.cost_sum]

theorem all_small {ζ : ℝ} (pos : 0 < ζ) (small : 42 * D.reserve ζ ≤ 1) (j : ℕ) :
    42 * D.allowance ζ j ≤ 1 := by
  have bound (i) (hi : i ≤ k) : D.allowance ζ i ≤ D.reserve ζ :=
    (Finset.single_le_sum (f := D.allowance ζ)
      (fun r _ => (D.allowance_pos pos r).le) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))).trans
      (D.allowance_sum ζ)
  by_cases h : j ≤ k
  · linarith only [bound j h, small]
  have c := bound 0 (Nat.zero_le _)
  have z : D.allowance ζ j = ζ := by
    simp [allowance, pad, h, show ¬ j + 1 ≤ k by omega]
  rw [z]
  unfold allowance at c
  linarith only [D.pad_nn 0, D.pad_nn (0 + 1), c, small]

theorem travel_bound (ζ : ℝ) : D.travelBound ζ ≤ 2 * D.total + 6 * D.reserve ζ := by
  rw [travelBound, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_succ',
    pad_left, abs_zero, add_zero]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (D.allowance_sum ζ) (by norm_num))
  rw [total, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [pad_eq (Finset.mem_range.mp hj)]
  exact D.nb j (Finset.mem_range.mp hj)

end Band

end SquarePacking.Deficiency.ColumnPitch
