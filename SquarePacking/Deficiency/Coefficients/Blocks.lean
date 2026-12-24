module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Signed tilted blocks

The count including the lower rows uses the incidence relation between rows
and columns. The leading coefficient calculation concerns this family alone.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.Deficiency.Coefficients

namespace Blocks

def start (M B : ℕ) (Z : ℝ) (i : ℕ) := min M (B + ⌊(i : ℝ) / Z⌋₊)

def skip (P B : ℕ) (Z : ℝ) (j : ℕ) := min P ⌈((j + 1 - B : ℕ) : ℝ) * Z⌉₊

/-- Exactly the first pⱼ columns can meet row j. -/
theorem incidence {M B P i j : ℕ} {Z : ℝ} (hz : 0 < Z) (hi : i < P) (hj : j < M) :
    start M B Z i ≤ j ↔ i < skip P B Z j := by
  unfold start skip
  rw [min_le_iff, or_iff_right (not_le.mpr hj), lt_min_iff, and_iff_right hi,
    ← not_le, Nat.ceil_le, not_le, mul_comm, ← div_lt_iff₀' hz,
    ← Nat.floor_lt (by positivity)]
  omega

private theorem prefix_count {m k : ℕ} (h : k ≤ m) :
    (∑ i ∈ range m, if i < k then 1 else 0) = k := by
  rw [sum_boole, show {i ∈ range m | i < k} = range k by
    ext i
    simp only [mem_filter, mem_range]
    omega]
  simp

/-- The full count includes P tiles on each of the B lower rows. -/
theorem count {M B P : ℕ} {Z : ℝ} (hz : 0 < Z) :
    (∑ i ∈ range P, (M - start M B Z i)) +
      (∑ j ∈ range M, (P - skip P B Z j)) = P * M := by
  have cols : (∑ i ∈ range P, (M - start M B Z i)) = ∑ j ∈ range M, skip P B Z j := by
    calc
      _ = ∑ i ∈ range P, ∑ j ∈ range M, if start M B Z i ≤ j then 1 else 0 := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_boole, show {j ∈ range M | start M B Z i ≤ j} = Ico (start M B Z i) M by
          ext j
          simp [and_comm]]
        simp
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [← prefix_count (show skip P B Z j ≤ P from min_le_left ..)]
        refine sum_congr rfl fun i hi => ?_
        simp only [incidence hz (mem_range.mp hi) (mem_range.mp hj)]
  rw [cols, ← sum_add_distrib]
  simp [show ∀ j, skip P B Z j + (P - skip P B Z j) = P from fun j =>
    Nat.add_sub_of_le (min_le_left ..), mul_comm]

/-- Difference of the triangular corrections at a straight exit.
Here h = M-B and w includes the slack. -/
theorem straight {z d : ℝ} (hz : 0 < z) (hd : 0 < d) (h q w : ℝ) :
    q ^ 2 * d / z * h ^ 2 / 2 - (w - h * q * d) ^ 2 / (2 * z * d) =
      h * q * w / z - w ^ 2 / (2 * z * d) := by
  field_simp
  ring

/-- The truncated correction cancels the quadratic term in the width.
Here x = Pλ, z x = q d J and a = 1-q. -/
theorem truncated {z d : ℝ} (hd : 0 < d) (M B q w c x J : ℝ)
    (hx : z * x = q * d * J) :
    ((M * (1 - q) + B * q) * d + w) / d * (x + c) + z * (x + c) ^ 2 / (2 * d) -
      M * x * (1 - q) - B * x * q - z * x ^ 2 / (2 * d) =
      (M * (1 - q) + B * q + q * J) * c + (x + c) * w / d + z * c ^ 2 / (2 * d) := by
  field_simp
  linear_combination 2 * c * hx

/-- The error is quadratic in the departure from the stationary slope. -/
theorem stationary {T z : ℝ} (ht : 0 < T) (hz : 0 ≤ z) :
    T + 2 * z / T = 2 * Real.sqrt (2 * z) + (T - Real.sqrt (2 * z)) ^ 2 / T := by
  field_simp
  nlinarith [Real.sq_sqrt (show 0 ≤ 2 * z by positivity)]

def leading (b v r : ℝ) := 6 / b + 6 * b * v + 2 * (r + v / r) / v ^ 2

/-- Write v = x². All three contributions to the gap are nonnegative. -/
theorem minimum {b x r : ℝ} (hb : 0 < b) (hx : 0 < x) (hr : 0 < r) :
    16 ≤ leading b (x ^ 2) r ∧ leading 1 1 1 = 16 := by
  refine ⟨?_, by norm_num [leading]⟩
  have gap : leading b (x ^ 2) r - 16 =
      6 * (b * x - 1) ^ 2 / b + 2 * (r - x) ^ 2 / (r * x ^ 4) +
      4 * (x - 1) ^ 2 * (3 * x ^ 2 + 2 * x + 1) / x ^ 3 := by
    unfold leading
    field_simp
    ring
  rw [← sub_nonneg, gap]
  positivity

end Blocks
end SquarePacking.Deficiency.Coefficients
