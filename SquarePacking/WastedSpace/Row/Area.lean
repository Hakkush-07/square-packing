module

public import SquarePacking.WastedSpace.FourAngles.FirstExtra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Area and rounding on a row of tile counts -/

@[expose] public section
noncomputable section

open Filter Set Real
open scoped Topology

namespace SquarePacking.WastedSpace.Row

open FourAngles NonintegerOptima

variable {k n : ℕ}

/-- Use the row ending at a perfect square, so the next grid side
is constant across all its counts. -/
theorem roots (h : n ∈ Ioc (k ^ 2) ((k + 1) ^ 2)) :
    (k : ℝ) < √n ∧ √n ≤ minimumSide n ∧ minimumSide n ≤ k + 1 := by
  have a : (k : ℝ) ^ 2 < n := by exact_mod_cast h.1
  have b := minimumSide_mono h.2
  rw [minimumSide_sq,Nat.cast_add,Nat.cast_one] at b
  exact ⟨(lt_sqrt (by positivity)).mpr a,sqrt_le_iff.mpr
    ⟨(minimumSide_attained _).1,minimum_area n⟩,b⟩

theorem row_gap (h : n ∈ Ioc (k ^ 2) ((k + 1) ^ 2)) :
    gridGap n = k + 1 - √n := by
  obtain ⟨lo,mid,hi⟩ := roots h
  have eq : ⌈√n⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega),Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    exact ⟨lo,mid.trans hi⟩
  rw [gridGap,eq,Nat.cast_add,Nat.cast_one]

theorem area_nonneg (n : ℕ) : 0 ≤ minimumSide n - √n :=
  sub_nonneg.mpr (sqrt_le_iff.mpr ⟨(minimumSide_attained _).1,minimum_area n⟩)

theorem row_scale (h : k ^ 2 ≤ n) :
    (k : ℝ) ^ (2 / 5 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
  have low : (k : ℝ) ^ 2 ≤ n := by exact_mod_cast h
  have le := rpow_le_rpow (by positivity) low (by norm_num : (0 : ℝ) ≤ 1 / 5)
  rwa [← rpow_natCast_mul (Nat.cast_nonneg k),
    show (2 : ℕ) * (1 / 5 : ℝ) = 2 / 5 by norm_num] at le

/-- The existing construction controls the upper error independently
of how close the area side is to the next grid. -/
theorem count_upper (hn : 0 < n) :
    (n : ℝ) ^ (1 / 5 : ℝ) * (CompressionAngles.side 4 n - √n) ≤
      sideCoefficient * gridGap n ^ (2 / 5 : ℝ) + 610000 * (n : ℝ) ^ (-(1 / 40) : ℝ) := by
  have pn : 0 < (n : ℝ) := by positivity
  have h : CompressionAngles.side 4 n - √n ≤
      sideCoefficient * gridGap n ^ (2 / 5 : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ) +
      610000 / (n : ℝ) ^ (9 / 40 : ℝ) := by linarith only [all_counts hn]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n : ℝ) ^ (1 / 5 : ℝ))).trans_eq
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (n : ℝ) ^ (1 / 5 : ℝ) ≠ 0),
    ← mul_div_assoc,mul_comm _ (610000 : ℝ),mul_div_assoc,← rpow_sub pn]
  norm_num

theorem count_compare (n : ℕ) :
    (n : ℝ) ^ (1 / 5 : ℝ) * (minimumSide n - √n) ≤
      (n : ℝ) ^ (1 / 5 : ℝ) * (CompressionAngles.side 4 n - √n) :=
  mul_le_mul_of_nonneg_left (sub_le_sub (minimum_le (by decide : 1 ≤ 4) n) le_rfl) (by positivity)

theorem every_count {Q : ℕ → Prop}
    (h : ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ioc (k ^ 2) ((k + 1) ^ 2), Q n) :
    ∀ᶠ n in atTop, Q n := by
  obtain ⟨K,bound⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop (K ^ 2)] with n hn
  let k := Nat.sqrt (n - 1)
  have a : k ^ 2 ≤ n - 1 := by simpa only [sq] using Nat.sqrt_le (n - 1)
  have b : n - 1 < (k + 1) ^ 2 := Nat.lt_succ_sqrt' (n - 1)
  have big : K ≤ k := by
    by_contra! small
    have : (k + 1) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left small 2
    omega
  exact bound k big n ⟨by omega,by omega⟩

end SquarePacking.WastedSpace.Row
