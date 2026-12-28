module

public import SquarePacking.Finite.Goebel.Variable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One fixed tilt for every sufficiently large grid

Scaling the stack limit by 1-α/2 lowers the starting index.
The explicit offset leaves a strict margin. Both coordinates of the tilt use the same square root.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

open Real WastedSpace.Staircase

private theorem coordinates {q H c s : ℝ} (cp : 0 < c) (sp : 0 < s) (hi : H < q)
    (unit : c ^ 2 + s ^ 2 = 1) (wall : q * c + s = H) :
    c = (q * H - √(q ^ 2 + 1 - H ^ 2)) / (q ^ 2 + 1) ∧
    s = (H + q * √(q ^ 2 + 1 - H ^ 2)) / (q ^ 2 + 1) := by
  have sign : 0 ≤ q * s - c := by
    apply nonneg_of_mul_nonneg_left _ sp
    linarith only [mul_lt_mul_of_pos_right (wall.trans_lt hi) (show 0 < 1 + c by positivity),
      congrArg (fun v => q * v) unit, sp]
  have root : √(q ^ 2 + 1 - H ^ 2) = q * s - c := by
    rw [← wall, ← sqrt_sq sign]
    congr 1
    linear_combination -(q ^ 2 + 1) * unit
  rw [root, ← wall]
  constructor <;> rw [eq_div_iff (by positivity)] <;> ring

/-- The same offset and one tilt for the whole tail of grids. -/
theorem fixed_tilt {α Δ : ℝ} (ha : 0 < α) (hd : 0 < Δ)
    (room : α / 2 + Δ < 1) :
    let D := 1 - α / 2
    let h := α / 2 + Δ - Δ ^ 3 / (27 * D)
    let q := (⌈9 * D / (2 * Δ ^ 2)⌉₊ : ℝ)
    let H := q - 1 + h
    let B := q ^ 2 + 1 - H ^ 2
    let c := (q * H - √B) / (q ^ 2 + 1)
    let s := (H + q * √B) / (q ^ 2 + 1)
    α / 2 < h ∧ h < α / 2 + Δ ∧ 0 < c ∧ 0 < s ∧ s < 2 * Δ / 3 ∧
      c ^ 2 + s ^ 2 = 1 ∧ q * c + s = H ∧
      ∀ k : ℕ, ⌈27 * D / (2 * Δ ^ 3) - α / 2⌉₊ ≤ k →
        Fits {0, arccos c} (box (k + h) (k + h)) (↑(k ^ 2 + ⌊α * k⌋₊ : ℕ) : ℝ) := by
  intro D h q H B c s
  have tr : 3 / Δ * (Δ / 3) = 1 := by field_simp
  have off : α / 2 + 3 * (Δ / 3) - (Δ / 3) ^ 2 * (Δ / 3 / D) = h := by
    have dp : 0 < D := by unfold D; linarith
    unfold h
    field_simp
    ring
  have depth : D * (3 / Δ) ^ 2 / 2 = 9 * D / (2 * Δ ^ 2) := by rw [div_pow]; ring
  have result := calibrated_stacks (y := α/2) tr (by positivity) (half_pos ha).le (by linarith)
  dsimp only at result
  rw [off, depth] at result
  obtain ⟨lo, hi, u, v, cp, sp, sl, unit, wall, fit⟩ := result
  have high : H < q := by unfold H; linarith
  obtain ⟨cu, sv⟩ : u = c ∧ v = s := coordinates cp sp high unit wall
  rw [← cu, ← sv]
  refine ⟨lo, by linarith, cp, sp, by linarith, unit, wall, ?_⟩
  intro k hk
  have base : 27 * D / (2 * Δ ^ 3) - α / 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have id : D * (3 / Δ) ^ 3 = 2 * (27 * D / (2 * Δ ^ 3)) := by rw [div_pow]; ring
  apply (fit k (by change D * _ ≤ _; linarith only [base, id])).lower
  push_cast
  linarith only [Nat.floor_le (show 0 ≤ α * (k : ℝ) by positivity), sq_nonneg α]

end SquarePacking.Goebel.Bands
