module

public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # A comparison sequence with infinitely many large inverse jumps

This is an abstract example, independent of the packing theorems.
At each power of eight the capacity per deletion increases by a factor
of 32. The inverse cost is subadditive and has order k^(3/8).
-/

@[expose] public section

open Filter Asymptotics

namespace SquarePacking.Deficiency.Thresholds.Example

def capacity (d : ℕ) : ℕ := d * 32 ^ Nat.log 8 d

def cutoff (d : ℕ) : ℕ := capacity d + 1

noncomputable def cost (k : ℕ) : ℕ := sInf {d : ℕ | k ≤ capacity d}

private theorem factor_mono {d e : ℕ} (h : d ≤ e) :
    32 ^ Nat.log 8 d ≤ 32 ^ Nat.log 8 e :=
  Nat.pow_le_pow_right (by decide) (Nat.log_mono_right h)

theorem superadditive (d e : ℕ) : capacity d + capacity e ≤ capacity (d + e) := by
  unfold capacity
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left d (factor_mono (Nat.le_add_right ..)))
    (Nat.mul_le_mul_left e (factor_mono (Nat.le_add_left ..)))

private theorem fits (k : ℕ) : k ≤ capacity (cost k) :=
  Nat.sInf_mem (s := {d : ℕ | k ≤ capacity d})
    ⟨k, Nat.le_mul_of_pos_right _ (by positivity : 0 < 32 ^ Nat.log 8 k)⟩

/-- Exactly the indices smaller than the cutoff have cost at most d. -/
theorem inverse (k d : ℕ) : cost k ≤ d ↔ k < cutoff d := by
  rw [cutoff, Nat.lt_succ_iff]
  exact ⟨fun h => (fits k).trans (Nat.mul_le_mul h (factor_mono h)),
    fun h => Nat.sInf_le (s := {e : ℕ | k ≤ capacity e}) h⟩

theorem monotone : Monotone cost :=
  fun _ n h => (inverse _ _).mpr (Nat.lt_succ_of_le (h.trans (fits n)))

theorem subadditive (m n : ℕ) : cost (m + n) ≤ cost m + cost n :=
  (inverse _ _).mpr (Nat.lt_succ_of_le
    ((Nat.add_le_add (fits m) (fits n)).trans (superadditive _ _)))

theorem one : cost 1 = 1 := by
  have lo : ¬cost 1 ≤ 0 := by rw [inverse]; decide
  have hi : cost 1 ≤ 1 := by rw [inverse]; decide
  omega

private theorem powers (d : ℕ) :
    capacity d ^ 3 ≤ d ^ 8 ∧ d ^ 8 ≤ (32 * capacity d) ^ 3 := by
  by_cases hd : d = 0
  · simp [hd, capacity]
  have lo := Nat.pow_le_pow_left (Nat.pow_log_le_self 8 hd) 5
  have hi := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 8) d).le 5
  have eq (j : ℕ) : (8 ^ j) ^ 5 = ((32 : ℕ) ^ j) ^ 3 := by
    rw [pow_right_comm, pow_right_comm 32]
    rfl
  rw [eq] at lo
  rw [eq, pow_succ' 32, mul_pow] at hi
  unfold capacity
  rw [mul_pow, mul_pow 32, mul_pow, show d ^ 8 = d ^ 3 * d ^ 5 by ring]
  refine ⟨Nat.mul_le_mul_left _ lo, ?_⟩
  rw [mul_left_comm (32 ^ 3)]
  exact Nat.mul_le_mul_left _ hi

private theorem root_test (k d : ℕ) :
    (k : ℝ) ^ (3 / 8 : ℝ) ≤ d ↔ k ^ 3 ≤ d ^ 8 := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0),
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  norm_cast

theorem cost_theta :
    (fun k : ℕ => (cost k : ℝ)) =Θ[atTop] (fun k => (k : ℝ) ^ (3 / 8 : ℝ)) := by
  constructor
  · apply IsBigO.of_bound (1 + (32 : ℝ) ^ (3 / 8 : ℝ))
    filter_upwards [eventually_ge_atTop 1] with k hk
    have pos : 1 ≤ cost k := one.symm.le.trans (monotone hk)
    have prev : capacity (cost k - 1) < k := by
      have h := (inverse k (cost k - 1)).not.mp (by omega)
      unfold cutoff at h
      omega
    have le := (powers (cost k - 1)).2.trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 prev.le) 3)
    have bound : ((cost k - 1 : ℕ) : ℝ) ≤ ((32 * k : ℕ) : ℝ) ^ (3 / 8 : ℝ) := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0),
        ← Real.rpow_mul_natCast (by positivity)]
      norm_num
      exact_mod_cast le
    rw [Nat.cast_sub pos, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
      Real.mul_rpow (by positivity) (by positivity)] at bound
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have := Real.one_le_rpow (by exact_mod_cast hk : (1 : ℝ) ≤ k) (by norm_num : (0 : ℝ) ≤ 3 / 8)
    linarith
  · apply IsBigO.of_bound 1
    filter_upwards with k
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact (root_test _ _).mpr ((Nat.pow_le_pow_left (fits k) 3).trans (powers _).1)

theorem jumps (j : ℕ) : 32 * cutoff (8 ^ (j + 1) - 1) < cutoff (8 ^ (j + 1)) := by
  have pos : 1 ≤ 8 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
  have exp := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero j)
    (show 8 ^ (j + 1) - 1 < 8 ^ (j + 1) by omega)
  have le := Nat.mul_le_mul_left (8 ^ (j + 1) - 1) (Nat.pow_le_pow_right
    (by decide : 0 < 32) (Nat.le_of_lt_succ exp))
  have split : (8 ^ (j + 1) - 1) * 32 ^ j + 32 ^ j = 8 ^ (j + 1) * 32 ^ j := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
  have hp : 1 ≤ 32 ^ j := Nat.one_le_pow _ _ (by decide)
  unfold cutoff capacity
  rw [Nat.log_pow (by decide : 1 < 8), pow_succ' 32, mul_left_comm (8 ^ (j + 1)) 32]
  omega

end SquarePacking.Deficiency.Thresholds.Example
