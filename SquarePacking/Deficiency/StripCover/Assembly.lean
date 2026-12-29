module

public import SquarePacking.Deficiency.StripCover.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Building arcs and their price estimate from local tile data -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered

theorem Stack.grid_faces {N : ℕ} (W : Window N) (S : Stack) {X σ : ℝ}
    (h : ∀ j ≤ N, faceX (S.tile j) σ = X ∧ slope (S.tile j) = 0) :
    S.tilt W = 0 ∧ ∀ z, S.trace W X σ z = 0 := by
  constructor
  · apply Finset.sum_eq_zero
    intro j hj
    rw [(h j (Nat.le_of_lt (Finset.mem_range.mp hj))).2, mul_zero]
  intro z
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨eq, zero⟩ := h _ (S.index_le hj z)
  unfold Stack.position Stack.atCut
  rw [eq, zero, sub_self, mul_zero, add_zero, mul_zero]

namespace Layout

variable {N k : ℕ} (D : Layout k N) (W : Window N)

def arc (i : ℕ) : Arc := ⟨D.F.v i, D.F.travel i, (D.stack i).tilt W⟩

def err (i : ℕ) := 2 * D.d i + (N : ℝ) * W.rate * |D.F.b (i + 1)|

theorem err_nn {i : ℕ} (hi : i < k) : 0 ≤ D.err W i := by
  have d := (abs_nonneg _).trans (D.near i hi 0 (Nat.zero_le _))
  have w := W.nn
  unfold err
  positivity

theorem zero : (D.arc W 0).tilt = 0 ∧ (D.arc W (k + 1)).tilt = 0 :=
  ⟨(Stack.grid_faces W (D.stack 0) D.left).1, (Stack.grid_faces W (D.stack (k + 1)) D.right).1⟩

theorem max_tilt {H : ℝ} (wh : ∀ x, W.weight x ≤ H) {i : ℕ} (hi : i < k) :
    |(D.arc W (i + 1)).tilt| ≤ H * D.B :=
  ((D.stack (i + 1)).tilt_bound W wh).trans (mul_le_mul_of_nonneg_left
    (D.slopes_le _ (by omega)) ((W.positive 0).trans (wh _)))

theorem near_mean {i : ℕ} (hi : i < k) :
    |(D.arc W (i + 1)).tilt - D.F.b (i + 1)| ≤ D.d i + N * W.rate * |D.F.b (i + 1)| :=
  (D.stack (i + 1)).tilt_close W (D.near i hi)

theorem angle_fit {i : ℕ} (hi : i < k) {x : ℝ} (fit : abs (x - |D.F.b (i + 1)|) ≤ D.d i) :
    abs (x - |(D.arc W (i + 1)).tilt|) ≤ D.err W i := by
  have b := (abs_abs_sub_abs_le_abs_sub _ _).trans (D.near_mean W hi)
  rw [abs_sub_comm] at b
  apply (abs_sub_le _ |D.F.b (i + 1)| _).trans
  unfold err
  linarith only [fit, b]

def scan {H : ℝ} (wh : ∀ x, W.weight x ≤ H) : Scan N k (D.arc W) (D.err W) where
  W := W
  S := D.stack
  m := D.m
  ε i := (D.F.step i).trim
  H := H
  u := W.rate * D.B
  nh := (W.positive 0).trans (wh _)
  nu := mul_nonneg W.nn D.nn
  height := wh
  pair := D.pair
  change i hi := mul_le_mul_of_nonneg_left (D.positions i hi) W.nn
  tilt _ _ := rfl
  shift i _ := (D.F.shift i).symm
  left := (Stack.grid_faces W (D.stack 0) D.left).2
  right := (Stack.grid_faces W (D.stack (k + 1)) D.right).2
  cap i hi j hj := by
    have b := (abs_abs_sub_abs_le_abs_sub _ _).trans (D.near i hi j hj)
    exact (inclination_le_slope (D.q (i + 1) j)).trans
      (sub_le_iff_le_add'.mp (abs_le.mp (D.angle_fit W hi b)).2)

/-- There is no per-column rounding cost independent of the local errors. -/
theorem travel :
    travelError (D.arc W) k ≤ ∑ i ∈ Finset.range k, (6 * D.F.ε (i + 1) + D.err W i) := by
  rw [travelError, Nat.Ico_zero_eq_range]
  refine Finset.sum_le_sum fun i hi => ?_
  have ik := Finset.mem_range.mp hi
  apply (abs_sub_le _ (D.F.b (i + 1)) _).trans
  apply add_le_add
  · change |D.F.travel (i + 1) - _| ≤ _
    rw [Route.travel, add_sub_cancel_left]
    exact (D.F.step _).close
  rw [abs_sub_comm]
  unfold err
  linarith only [D.near_mean W ik, (abs_nonneg _).trans (D.near i ik 0 (Nat.zero_le _))]

end Layout

end SquarePacking.Deficiency.StripCover
