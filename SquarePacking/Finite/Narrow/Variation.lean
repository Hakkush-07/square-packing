module

public import SquarePacking.Finite.Narrow.Walk
import Mathlib.Tactic.Linarith

/-! # Total variation of the folded slopes

The three bounds on a single tile are the algebraic inputs. No constraint
on non-neighbouring tiles is used for the lower bound. -/

@[expose] public section
noncomputable section

namespace SquarePacking.Narrow

open Finset Real

/-- Universal one-tile inequalities checked in verification/external/narrow.
The last bound is needed only at the odd threshold. -/
structure LocalBounds : Prop where
  endTile : ∀ W a θ : ℝ, 1 + alpha W * |a| ≤ cost W 0 a θ
  variation : ∀ W a b θ X : ℝ, 1 ≤ W → W ≤ 2 → fold a ≤ X → fold b ≤ X → X ≤ 1 →
    floorCost W X + alpha W * |fold a - fold b| ≤ cost W a b θ
  oddTile : ∀ W a b θ : ℝ, 2 * √2 - 1 ≤ W → W ≤ 23 / 12 →
    1 + alpha W * |fold a - fold b| ≤ cost W a b θ ∨
    2 * √2 - W + alpha W * |parity a + parity b| ≤ cost W a b θ

theorem end_right (h : LocalBounds) (W a θ : ℝ) : 1 + alpha W * |a| ≤ cost W a 0 θ := by
  simpa only [cost, zero_sub, sub_zero, abs_neg, add_comm] using h.endTile W a θ

theorem peak (k : ℕ) (m : ℕ → ℝ) :
    ∃ j ≤ k, ∀ i ≤ k, fold (m i) ≤ fold (m j) := by
  obtain ⟨j, hj, top⟩ := exists_max_image (range (k + 1)) (fun i => fold (m i))
    (by simp)
  exact ⟨j, Nat.le_of_lt_succ (mem_range.mp hj),
    fun i hi => top i (mem_range.mpr (Nat.lt_succ_of_le hi))⟩

private theorem variation_sum (f : ℕ → ℝ) {k j : ℕ} (hj : j ≤ k) :
    2 * f j ≤ f 0 + f k + ∑ i ∈ range k, |f i - f (i + 1)| := by
  have rise (t : ℕ) : f t ≤ f 0 + ∑ i ∈ range t, |f i - f (i + 1)| := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ]
      linarith [neg_le_abs (f t - f (t + 1))]
  induction k with
  | zero => simp only [Nat.le_zero.mp hj, range_zero, sum_empty]; linarith
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hj with e | h
    · rw [e]
      linarith [rise (k + 1)]
    · rw [sum_range_succ]
      linarith [ih (Nat.le_of_lt_succ h), le_abs_self (f k - f (k + 1))]

/-- Each interior cost pays a common base and the variation. An exceptional
stronger bound at one index can pay a bonus as well. -/
theorem variation_bound (h : LocalBounds) {k j : ℕ} {W : ℝ} (m θ : ℕ → ℝ)
    (lo : 1 ≤ W) (hi : W ≤ 2) (hj : j ≤ k) (top : ∀ i ≤ k, fold (m i) ≤ fold (m j))
    (bonus : ℕ → ℝ) (extra : ∀ i < k, bonus i = 0 ∨
      floorCost W (fold (m j)) + bonus i + alpha W * |fold (m i) - fold (m (i + 1))| ≤
        cost W (m i) (m (i + 1)) (θ (i + 1))) :
    2 + 2 * alpha W * fold (m j) + k * floorCost W (fold (m j)) +
      ∑ i ∈ range k, bonus i ≤ total k W m θ := by
  have pos : 0 ≤ alpha W := by unfold alpha; linarith
  have each (i : ℕ) (hi' : i ∈ range k) :
      floorCost W (fold (m j)) + bonus i + alpha W * |fold (m i) - fold (m (i + 1))| ≤
        cost W (m i) (m (i + 1)) (θ (i + 1)) := by
    have i' := mem_range.mp hi'
    rcases extra i i' with e | e
    · rw [e, add_zero]
      exact h.variation _ _ _ _ _ lo hi (top i i'.le) (top (i + 1) i') (fold_bounds _).2.1
    · exact e
  have sum := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at sum
  have tv := variation_sum (fun i => fold (m i)) hj
  unfold total
  linarith only [sum, mul_le_mul_of_nonneg_left tv pos,
    mul_le_mul_of_nonneg_left (fold_bounds (m 0)).2.2 pos,
    mul_le_mul_of_nonneg_left (fold_bounds (m k)).2.2 pos,
    h.endTile W (m 0) (θ 0), end_right h W (m k) (θ (k + 1))]

theorem folded_bound (h : LocalBounds) (k : ℕ) {W : ℝ} (m θ : ℕ → ℝ)
    (lo : 1 ≤ W) (hi : W ≤ 2) :
    ∃ X : ℝ, 0 ≤ X ∧ X ≤ 1 ∧
      2 + 2 * alpha W * X + k * floorCost W X ≤ total k W m θ := by
  obtain ⟨j, hj, top⟩ := peak k m
  refine ⟨_, (fold_bounds (m j)).1, (fold_bounds _).2.1, ?_⟩
  simpa using variation_bound h m θ lo hi hj top (fun _ => 0) (fun _ _ => .inl rfl)

theorem even_lower (h : LocalBounds) {k : ℕ} {W : ℝ} (m θ : ℕ → ℝ) (even : ¬ Odd k)
    (lo : 1 ≤ W) (hi : W ≤ 2) : Admissible k W (total k W m θ) := by
  obtain ⟨X, hx, hx', bound⟩ := folded_bound h k m θ lo hi
  by_cases hit : floorCost W X = 1
  · rw [hit] at bound
    left
    linarith [mul_nonneg (show 0 ≤ alpha W by unfold alpha; linarith) hx]
  have pos : 0 < X := hx.lt_of_ne (fun he => hit (by simp [floorCost, ← he]))
  right
  refine ⟨X, pos, hx', fun hk => (even hk).elim, ?_⟩
  unfold floorCost at bound hit
  rw [ite_eq_right pos.ne'] at bound hit
  rw [min_eq_right (le_of_not_ge (fun he => hit (min_eq_left he)))] at bound
  exact bound

/-- The excess over the diamond cost controls the square of the slope defect. -/
theorem step_bound {W X : ℝ} (hi : W ≤ 2) (hx : 0 < X) (hx' : X ≤ 1) :
    2 * √2 - W + alpha W * (1 - X) ^ 2 ≤ step W X := by
  have H : 2 + (1 - X) ^ 2 ≤ span X := by
    unfold span
    apply le_of_mul_le_mul_right _ hx
    rw [add_mul X, one_div_mul_cancel hx.ne']
    linarith only [mul_nonneg (sub_nonneg.mpr hx') (sq_nonneg (1 - X))]
  have z : 2 ≤ span X := by linarith [sq_nonneg (1 - X)]
  have r := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have p : 0 < 3 - 2 * √2 := by nlinarith
  have root : span X + 2 * √2 - 2 ≤ √(span X ^ 2 + 2 * span X) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [r, mul_nonneg (sub_nonneg.mpr z) p.le]
  unfold step alpha
  linarith only [root, mul_le_mul_of_nonneg_left H (show 0 ≤ 1 - W / 2 by linarith)]

end SquarePacking.Narrow
