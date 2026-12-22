module

public import SquarePacking.WastedSpace.NonintegerOptima.Slices
public import SquarePacking.WastedSpace.Orientations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three signed orientations uniformly below an integer -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.NonintegerOptima

open Staircase Set

/-- The angle of the main stacks is chosen after their height. -/
private theorem main_stacks {x h r : ℝ} {n : ℕ} (hq : 2000000 ≤ x)
    (base : x ^ 4 ≤ h) (more : r * x ^ 8 ≤ h) (eq : (n : ℝ) = h + r)
    (hr : 0 < r) (half : r ≤ 2) :
    ∃ f : Frame, f.t * x ^ 4 ≤ 7 ∧ h * f.D = n + f.t := by
  let b := 7 / x ^ 4
  have xp : 1 ≤ x := by linarith
  have big : 10000000 ≤ x ^ 4 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) (by linarith : 100 ≤ x) 4]
  have bp : 0 < b := by unfold b; positivity
  have sm : b ≤ 1 / 1000000 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have right : 3 * (r + b) ≤ h * b ^ 2 := by
    unfold b
    field_simp
    linarith
  obtain ⟨f, ft, height⟩ := short_frame eq (by linarith) hr (by linarith) bp sm right
  exact ⟨f, (le_div_iff₀ (by positivity)).mp ft, height⟩

/-- Using the same auxiliary angle on every slice costs at most 422k/q⁴,
where q is any sufficiently large integer with q⁷ ≤ k and r q¹¹ ≤ k. -/
theorem at_scale {q k : ℕ} {r : ℝ} (hq : 2000000 ≤ (q : ℝ))
    (hr : 0 < r) (half : r ≤ 2)
    (size : (q : ℝ) ^ 7 ≤ k) (limit : r * (q : ℝ) ^ 11 ≤ k) :
    orientationWaste 3 (k - r) ≤ 422 * (k : ℝ) / (q : ℝ) ^ 4 := by
  let x : ℝ := q
  change 2000000 ≤ x at hq
  change x ^ 7 ≤ k at size
  change r * x ^ 11 ≤ k at limit
  have xp : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have x2 : x ≤ x ^ 2 := le_self_pow₀ x1 (by decide)
  have x3 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ x1 (by decide)
  have x4 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ x1 (by decide)
  have x7 : x ^ 4 ≤ x ^ 7 := pow_le_pow_right₀ x1 (by decide)
  let P := q + ⌈r * x ^ 5⌉₊
  let n := P * q ^ 3 + 2
  let h := (n : ℝ) - r
  have pn : (P : ℝ) = x + ⌈r * x ^ 5⌉₊ := by simp [P, x]
  have ne : (n : ℝ) = P * x ^ 3 + 2 := by simp [n, x]
  have split : (n : ℝ) = h + r := by unfold h; ring
  have lo : P * x ^ 3 ≤ h := by linarith
  have grow : x ^ 4 + r * x ^ 8 ≤ h := by
    rw [pn] at lo
    linarith only [lo, mul_le_mul_of_nonneg_right (Nat.le_ceil (r * x ^ 5)) (pow_pos xp 3).le]
  have base : x ^ 4 ≤ h := by linarith [show 0 ≤ r * x ^ 8 by positivity]
  have more : r * x ^ 8 ≤ h := by linarith
  have cap : (n : ℝ) * x ^ 3 ≤ 3 * k := by
    have extra : (x ^ 3 + 2) * x ^ 3 ≤ x ^ 7 := by
      linarith only [mul_le_mul_of_nonneg_right (show 3 ≤ x by linarith) (pow_pos xp 6).le,
        pow_le_pow_right₀ x1 (show 3 ≤ 6 by decide)]
    rw [ne, pn]
    linarith only [extra, size, limit, mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ r * x ^ 5 by positivity)).le (pow_pos xp 6).le]
  have spare : 10 * (n : ℝ) ≤ k := by
    linarith [mul_le_mul_of_nonneg_right (show 30 ≤ x ^ 3 by linarith)
      (Nat.cast_nonneg (α := ℝ) n)]
  have nk : n ≤ k := (Nat.cast_le (α := ℝ)).mp (by linarith)
  obtain ⟨f, ft, height⟩ := main_stacks hq base more split hr half
  obtain ⟨γ, fill⟩ := ends (q := q) hq f ft base lo (by change h ≤ P * x ^ 3 + 2; linarith)
  have hp : 0 ≤ h := by linarith
  have L : (k : ℝ) - r = ((k - n : ℕ) : ℝ) + h := by rw [Nat.cast_sub nk]; linarith
  have room : f.t * h + 2 * (4 * (q : ℝ) ^ 2) ≤ ((k - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub nk]
    change f.t * h + 2 * (4 * x ^ 2) ≤ _
    linarith [mul_le_of_le_one_left hp (show f.t ≤ 1 by linarith [f.small])]
  have fit := f.square (by simp) (by simp) height L (by positivity) hp room fill
  have cost : 2 * ((k : ℝ) - r) * f.t + 4 * (34 * h / x) ≤ 422 * k / x ^ 4 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [add_mul, show 4 * (34 * h / x) * x ^ 4 = 136 * h * x ^ 3 by field_simp; ring]
    linarith only [cap, mul_le_mul_of_nonneg_left ft (by linarith : 0 ≤ (k : ℝ) - r),
      mul_le_mul_of_nonneg_right (show h ≤ n by linarith) (pow_pos xp 3).le, hr]
  apply restricted_of_fits (by linarith) {0, f.β, γ}
  · exact (Finset.card_insert_le ..).trans
      (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
  · simp only [Finset.coe_insert, Finset.coe_singleton]
    apply fit.lower
    change _ - 422 * k / x ^ 4 ≤ _ - _ - 4 * (34 * h / x)
    linarith only [cost]

end SquarePacking.WastedSpace.NonintegerOptima
