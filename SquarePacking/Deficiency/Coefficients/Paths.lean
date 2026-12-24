module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer certificate for the separated-tilt path inequality

The recurrence checker supplies a potential on the grid. A potential need
only dominate every incoming step, so no choice of maximizer is needed.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.Deficiency.Coefficients

namespace Paths

/-- Integer prices are rounded down before taking any maxima. -/
def price (n a k : ℕ) : ℤ := (a : ℤ) * Nat.sqrt (k * n ^ 5)

theorem price_le {n : ℕ} (hn : 0 < n) (a k : ℕ) :
    (price n a k : ℝ) ≤ a * (n : ℝ) ^ 3 * Real.sqrt (k / (n : ℝ)) := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  have eq : (n : ℝ) ^ 3 * Real.sqrt (k / (n : ℝ)) = Real.sqrt (k * (n : ℝ) ^ 5) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity), ← Real.sqrt_mul
      (by positivity)]
    congr 1
    field_simp
  rw [mul_assoc, eq]
  unfold price
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  exact_mod_cast Nat.sqrt_le' (k * n ^ 5)

/-- Gain scaled by b n³, including the rounding allowance at the new level. -/
def gain (n b j k : ℕ) : ℤ :=
  2 * b * ((k : ℤ) ^ 2 - (j : ℤ) ^ 2) * ((n : ℤ) - k) + 4 * b * k

/-- The second recurrence moves the endpoint contribution out of the sum. -/
theorem alternate (n b j k : ℕ) :
    gain n b j k + 2 * b * (j : ℤ) ^ 2 * ((n : ℤ) - j) =
      2 * b * (j : ℤ) ^ 2 * ((k : ℤ) - j) + 4 * b * k +
      2 * b * (k : ℤ) ^ 2 * ((n : ℤ) - k) := by
  unfold gain
  ring

structure Certificate (n a b : ℕ) (F : ℕ → ℤ) : Prop where
  start : F 0 = 0
  step : ∀ j k, j < k → k ≤ n → F j + gain n b j k - price n a (k - j) ≤ F k
  finish : ∀ k, 0 < k → k ≤ n → F k + 4 * b * k ≤ price n a k

/-- The terminal allowance is additional to the one on the last positive step.
The empty path also satisfies the inequality. -/
theorem closed_path {n a b : ℕ} {F : ℕ → ℤ} (h : Certificate n a b F)
    (x : ℕ → ℕ) (m : ℕ) (start : x 0 = 0)
    (inc : ∀ i < m, x i < x (i + 1)) (stop : x m ≤ n) :
    (∑ i ∈ range m, gain n b (x i) (x (i + 1))) + 4 * b * x m ≤
      (∑ i ∈ range m, price n a (x (i + 1) - x i)) + price n a (x m) := by
  have chain : (∑ i ∈ range m, gain n b (x i) (x (i + 1))) ≤
      (∑ i ∈ range m, price n a (x (i + 1) - x i)) + F (x m) := by
    induction m with
    | zero => simp [start, h.start]
    | succ m ih =>
      have lt := inc m (by omega)
      have le := ih (fun i hi => inc i (by omega)) (by omega)
      rw [sum_range_succ, sum_range_succ]
      linarith only [le, h.step _ _ lt stop]
  by_cases zero : x m = 0
  · simpa [zero, h.start, price] using chain
  linarith only [chain, h.finish _ (by omega : 0 < x m) stop]

end Paths
end SquarePacking.Deficiency.Coefficients
