module

public import SquarePacking.Deficiency.StripCover.Window
public import SquarePacking.Deficiency.StripCover.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A column of tiles in a common system of height labels

A translation of the labels between consecutive columns is absorbed
into the phase. A given label therefore selects the same tile on both
faces of a column. Only the first N+1 rows are used.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered Window

structure Stack where
  phase : ℝ
  reduced : phase ∈ Ico (0 : ℝ) 1
  tile : ℕ → UnitSquare

variable {N : ℕ}

namespace Stack

variable (S : Stack)

def atCut (z : ℝ) (j : ℕ) := S.tile (index S.phase z j)

def weight (W : Window N) (z : ℝ) (j : ℕ) := W.lower (label z j + saw z S.phase)

def tilt (W : Window N) :=
  ∑ j ∈ Finset.range N, W.lower (center S.phase j) * slope (S.tile j)

def offset (W : Window N) (X σ : ℝ) :=
  ∑ j ∈ Finset.range N, W.lower (center S.phase j) * (faceX (S.tile j) σ - X)

def position (X σ z : ℝ) (j : ℕ) :=
  faceX (S.atCut z j) σ - X + saw z S.phase * slope (S.atCut z j)

def trace (W : Window N) (X σ z : ℝ) :=
  ∑ j ∈ Finset.range N, W.weight (label z j) * S.position X σ z j

def variation (N : ℕ) (X σ : ℝ) :=
  ∑ j ∈ Finset.range (N + 1), (|faceX (S.tile j) σ - X| + |slope (S.tile j)|)

def slopes (N : ℕ) := ∑ j ∈ Finset.range (N + 1), |slope (S.tile j)|

variable (W : Window N)

theorem weight_le (z : ℝ) (j : ℕ) : S.weight W z j ≤ W.weight (label z j) :=
  W.lower_le (by rw [add_sub_cancel_left]; exact saw_abs _ _)

theorem weight_change (T : Stack) (z : ℝ) (j : ℕ) :
    |S.weight W z j - T.weight W z j| ≤ W.rate * |saw z S.phase - saw z T.phase| := by
  unfold weight
  apply (W.lower_lip ..).trans
  rw [add_sub_add_left_eq_sub]

theorem read (X σ z : ℝ) :
    (∑ j ∈ Finset.range N, S.weight W z j * S.position X σ z j) =
      S.offset W X σ + S.tilt W * saw z S.phase := by
  have h := W.shift_sum S.reduced z
    (fun j => faceX (S.tile j) σ - X + saw z S.phase * slope (S.tile j))
  simp_rw [center_index S.reduced] at h
  unfold weight position atCut
  rw [h, offset, tilt, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem index_le {j : ℕ} (hj : j ∈ Finset.range N) (z : ℝ) : index S.phase z j ≤ N := by
  unfold index
  have lt := Finset.mem_range.mp hj
  split <;> omega

theorem sum_atCut (z : ℝ) (N : ℕ) (f : UnitSquare → ℝ) (nn : ∀ q, 0 ≤ f q) :
    (∑ j ∈ Finset.range N, f (S.atCut z j)) ≤ ∑ j ∈ Finset.range (N + 1), f (S.tile j) := by
  by_cases h : Int.fract z ≤ S.phase
  · simp only [atCut, index, ite_eq_left h]
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (nn _)
  simp only [atCut, index, ite_eq_right h]
  rw [Finset.sum_range_succ']
  exact le_add_of_nonneg_right (nn _)

theorem position_bound (X σ z : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, |S.position X σ z j|) ≤ S.variation N X σ := by
  refine le_trans ?_ (S.sum_atCut z N (fun q => |faceX q σ - X| + |slope q|)
    (by intros; positivity))
  refine Finset.sum_le_sum fun j _ => (abs_add_le ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((saw_abs ..).trans (by norm_num))

end Stack

end SquarePacking.Deficiency.StripCover
