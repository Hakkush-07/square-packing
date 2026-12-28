module

public import SquarePacking.WastedSpace.FourAngles.Inverse
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The upper coefficient for the first extra square -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Real Filter NonintegerOptima
open scoped Topology

/-- A common upper bound on the gap above the area side for all
counts at least k², using at most four orientations. -/
theorem area_gap {k n : ℕ} (hk : 1 ≤ k) (hn : k ^ 2 ≤ n) :
    CompressionAngles.side 4 n - √n ≤ sideCoefficient / (k : ℝ) ^ (2/5 : ℝ) +
      610000 / (k : ℝ) ^ (9/20 : ℝ) := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have low : (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
  have gap := rpow_le_rpow (gap_bounds n).1 (gap_bounds n).2.le
    (by norm_num : (0 : ℝ) ≤ 2/5)
  rw [one_rpow] at gap
  have c : 0 ≤ sideCoefficient := by unfold sideCoefficient; positivity
  have p := rpow_le_rpow (by positivity) low (by norm_num : (0 : ℝ) ≤ 1/5)
  have q := rpow_le_rpow (by positivity) low (by norm_num : (0 : ℝ) ≤ 9/40)
  rw [← rpow_natCast_mul kp.le,show (2 : ℕ) * (1/5 : ℝ) = 2/5 by norm_num] at p
  rw [← rpow_natCast_mul kp.le,show (2 : ℕ) * (9/40 : ℝ) = 9/20 by norm_num] at q
  have a := div_le_div_of_nonneg_left c (by positivity) p
  have b := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 610000) (by positivity) q
  have g := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gap c)
    (by positivity : 0 ≤ (n : ℝ) ^ (1/5 : ℝ))
  rw [mul_one] at g
  linarith only [all_counts (show 0 < n by exact lt_of_lt_of_le (by positivity) hn),g,a,b]

/-- Replace the distance to the grid by one and pay for the difference
between the area side and k in the smaller term. -/
theorem first_extra {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide (k ^ 2 + 1) - k) ≤
      sideCoefficient + 610001 * (k : ℝ) ^ (-(1 / 20) : ℝ) := by
  let n := k ^ 2 + 1
  have km : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have kp : 0 < (k : ℝ) := by linarith
  have area : (n : ℝ) = (k : ℝ) ^ 2 + 1 := by unfold n; push_cast; rfl
  have root : √n ≤ k + 1 / (k : ℝ) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ kp]
    linarith only [area, sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
      sq_nonneg (√n - k), show (0 : ℝ) ≤ 1 by norm_num]
  have t := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    (rpow_le_self_of_one_le km (by norm_num : (9/20 : ℝ) ≤ 1))
  have bd : minimumSide n - k ≤ sideCoefficient / (k : ℝ) ^ (2/5 : ℝ) +
      610001 / (k : ℝ) ^ (9/20 : ℝ) := by
    have u := add_le_add t (le_refl (610000 / (k : ℝ) ^ (9/20 : ℝ)))
    rw [← add_div,show (1 : ℝ) + 610000 = 610001 by norm_num] at u
    linarith only [minimum_le (by decide : 1 ≤ 4) n,area_gap hk (show k ^ 2 ≤ n by
      unfold n; omega),root,u]
  apply (mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ (k : ℝ) ^ (2/5 : ℝ))).trans_eq
  rw [mul_add, mul_div_cancel₀ _ (by positivity : (k : ℝ) ^ (2/5 : ℝ) ≠ 0),
    ← mul_div_assoc,mul_comm _ (610001 : ℝ),mul_div_assoc,← rpow_sub kp]
  norm_num

theorem first_extra_limsup :
    limsup (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide (k ^ 2 + 1) - k))
      atTop ≤ sideCoefficient := by
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/20)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have up : Tendsto (fun k : ℕ => sideCoefficient + 610001 * (k : ℝ) ^ (-(1/20) : ℝ))
      atTop (𝓝 sideCoefficient) := by
    simpa only [mul_zero,add_zero,Function.comp_def] using
      (small.const_mul 610001).const_add sideCoefficient
  refine (limsup_le_limsup ?_ ?_ up.isBoundedUnder_le).trans_eq up.limsup_eq
  · exact (eventually_ge_atTop 1).mono fun _ h => first_extra h
  · apply isCoboundedUnder_le_of_le _ (x := (0 : ℝ))
    intro k
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (minimumSide_attained _).1
    have h := minimum_area (k^2+1)
    push_cast at h
    linarith

end SquarePacking.WastedSpace.FourAngles
