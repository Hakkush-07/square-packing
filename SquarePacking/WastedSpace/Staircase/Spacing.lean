module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Width reset and separation in the three-orientation staircase

Two ingredients of the trapezoid construction in Section 6 of
*Three orientations suffice for optimal-order square packing*. The reset controls
each successive block. The separation test covers every pair of distinct upper
rows, including the staggered tiles in consecutive rows.
-/

@[expose] public section

namespace SquarePacking.WastedSpace.Staircase

/-- The ceiling in the choice of row count returns the width to the same
half-open interval, including when the argument of the ceiling is integral. -/
theorem width_reset (t w₀ W M p s : ℝ) (ht : 0 < t) :
    let r := ⌈(2 + w₀ - W) / t - M - 4 * p - 2 * s⌉
    let H := M + (r : ℝ) + 4 * p
    W - 2 + t * (H + 2 * s) ∈ Set.Ico w₀ (w₀ + t) := by
  intro r H
  have h₁ : (2 + w₀ - W) / t ≤ H + 2 * s := by
    dsimp [H, r]
    linarith [Int.le_ceil ((2 + w₀ - W) / t - M - 4 * p - 2 * s)]
  have h₂ : H + 2 * s - 1 < (2 + w₀ - W) / t := by
    dsimp [H, r]
    linarith [Int.ceil_lt_add_one ((2 + w₀ - W) / t - M - 4 * p - 2 * s)]
  exact ⟨by linarith [(div_le_iff₀ ht).mp h₁], by linarith [(lt_div_iff₀ ht).mp h₂]⟩

/-- In tile coordinates the step along a row is (1, -η). The projections
of the difference between two origins separate their unit squares on at
least one axis. Here k is the row distance and j the signed column offset. -/
theorem row_separation (t p : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) (hk : 1 ≤ k) (j : ℤ) :
    let c := 1 - t
    let stepInv := 1 / c - p * t
    let η := t * c / stepInv
    let pitch := 1 / c + 10 * t ^ 2
    let z := k * stepInv + (j : ℝ)
    1 ≤ z + k * pitch * p ∨ 1 ≤ k * pitch * c - η * z := by
  intro c stepInv η pitch z
  have hc : 3 / 4 ≤ c := by unfold c; linarith
  have hc₀ : 0 < c := by linarith
  have hc₁ : c ≤ 1 := by unfold c; linarith
  have hs : 1 ≤ stepInv := by
    unfold stepInv
    rw [le_sub_iff_add_le, le_div_iff₀ hc₀]
    have hpt := mul_le_mul_of_nonneg_right hp' ht.le
    nlinarith [mul_le_mul_of_nonneg_right hpt hc₀.le,
      mul_le_mul_of_nonneg_left hc₁ ht.le, show c = 1 - t from rfl]
  have hs' : stepInv ≤ 1 + 2 * t := by
    unfold stepInv
    apply sub_le_self _ (mul_nonneg hp ht.le) |>.trans
    rw [div_le_iff₀ hc₀]
    unfold c
    nlinarith
  have he : 0 ≤ η := by unfold η; positivity
  have he' : η ≤ t := by
    unfold η
    rw [div_le_iff₀ (by linarith : 0 < stepInv)]
    exact mul_le_mul_of_nonneg_left (hc₁.trans hs) ht.le
  have hv : 1 + 2 * t ^ 2 ≤ pitch * c := by
    unfold pitch
    rw [add_mul, div_mul_cancel₀ _ hc₀.ne']
    nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg t)]
  by_cases hz : 1 ≤ z
  · left
    exact hz.trans (le_add_of_nonneg_right (by unfold pitch; positivity))
  right
  rw [mul_assoc]
  by_cases h : k = 1
  · have hj : j ≤ -1 := by
      have hj' : (j : ℝ) < 0 := by
        unfold z at hz
        rw [h, Nat.cast_one, one_mul] at hz
        linarith
      have : j < 0 := by exact_mod_cast hj'
      omega
    have hz' : z ≤ 2 * t := by
      unfold z
      rw [h, Nat.cast_one, one_mul]
      linarith [show (j : ℝ) ≤ -1 by exact_mod_cast hj]
    rw [h, Nat.cast_one, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hz' he, mul_le_mul_of_nonneg_right he' ht.le]
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hvc : 1 ≤ pitch * c := by nlinarith
    have hz' := mul_le_mul_of_nonneg_left (le_of_not_ge hz) he
    nlinarith [mul_le_mul_of_nonneg_right hk' (by linarith : 0 ≤ pitch * c)]

end SquarePacking.WastedSpace.Staircase
