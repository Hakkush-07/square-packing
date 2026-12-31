module

public import SquarePacking.SquareCovering.Inverse.DeletionBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The inverse covering profile below a square count -/

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace SquarePacking.SquareCovering

namespace Inverse

theorem count_eq {k m : ℕ} (hk : 1 ≤ (k : ℝ)) (le : (m : ℝ) ≤ k) :
    ((k ^ 2 - m : ℕ) : ℝ) = (k : ℝ) ^ 2 - m := by
  have m2 := le.trans (le_self_pow₀ hk (by decide : 2 ≠ 0))
  rw [Nat.cast_sub (by exact_mod_cast m2), Nat.cast_pow]

theorem deleted_area {k m : ℕ} (hk : 10 ^ 80 + 1 ≤ (k : ℝ))
    (hm : (k : ℝ) ^ (3 / 8 : ℝ) ≤ m) (le : (m : ℝ) ≤ k) :
    ((k ^ 2 - m : ℕ) : ℝ) - side ⊤ (k ^ 2 - m) ^ 2 ≤ 2 * 10 ^ 27 * deletionScale k m := by
  let n := k ^ 2 - m
  have one : 1 ≤ (k : ℝ) := by linarith only [hk]
  have pk := zero_lt_one.trans_le one
  have count : (n : ℝ) = (k : ℝ) ^ 2 - m := count_eq one le
  have pm := (Real.rpow_pos_of_pos pk _).trans_le hm
  have lt : (n : ℝ) < (k : ℝ) ^ 2 := by linarith only [count, pm]
  have bound := deletion_upper hk hm le count.ge lt
  have root := (Real.sqrt_lt (Nat.cast_nonneg _) pk.le).mpr lt
  have top := side_le_sqrt ⊤ n
  have sum : √(n : ℝ) + side ⊤ n ≤ 2 * k := by linarith
  change (n : ℝ) - side ⊤ n ^ 2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right sum (sub_nonneg.mpr top),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), bound]

end Inverse

open Inverse

/-- Uniform order of the unused tile area between the first transition
and k saved tiles. The constants are independent of both k and m. -/
theorem deletion_bounds :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      (k : ℝ) ^ (3 / 8 : ℝ) ≤ m → m ≤ k →
      c * deletionScale k m ≤ ((k ^ 2 - m : ℕ) : ℝ) - side ⊤ (k ^ 2 - m) ^ 2 ∧
      ((k ^ 2 - m : ℕ) : ℝ) - side ⊤ (k ^ 2 - m) ^ 2 ≤ C * deletionScale k m := by
  obtain ⟨D, pd, low⟩ := deletion_lower
  refine ⟨1 / D, by positivity, 2 * 10 ^ 27, by norm_num, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (10 ^ 80 + 1))] with k hk
  intro m hm mk
  have h := Nat.cast_le (α := ℝ) |>.mpr mk
  refine ⟨?_, deleted_area hk hm h⟩
  rw [one_div, inv_mul_le_iff₀ pd]
  exact low (by linarith only [hk]) hm h (count_eq (by linarith only [hk]) h)

/-- Below the first transition the upper estimate still applies at
the transition scale. The lower estimate comes from area alone. -/
theorem few_deletions :
    ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (k : ℝ) ^ (3 / 8 : ℝ) →
      (k : ℝ) - √((k ^ 2 - m : ℕ) : ℝ) ≤ k - side ⊤ (k ^ 2 - m) ∧
      (k : ℝ) - side ⊤ (k ^ 2 - m) ≤ C * (k : ℝ) ^ (-(5 / 8) : ℝ) := by
  refine ⟨1 + 10 ^ 27, by norm_num, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (10 ^ 80 + 1))] with k hk
  intro m pm hm
  refine ⟨sub_le_sub_left (side_le_sqrt _ _) _, ?_⟩
  let n := k ^ 2 - m
  let b := (k : ℝ) ^ (3 / 8 : ℝ)
  have one : 1 ≤ (k : ℝ) := by linarith only [hk]
  have pk := zero_lt_one.trans_le one
  have le : b ≤ k := Real.rpow_le_self_of_one_le one (by norm_num)
  have count : (n : ℝ) = (k : ℝ) ^ 2 - m := count_eq one (hm.trans le)
  have lt : (n : ℝ) < (k : ℝ) ^ 2 :=
    count.trans_lt (sub_lt_self _ (by exact_mod_cast pm : (0 : ℝ) < m))
  have bound := deletion_upper hk le_rfl le ((sub_le_sub_left hm _).trans_eq count.symm) lt
  have top := (Real.sqrt_lt (Nat.cast_nonneg _) pk.le).mpr lt
  have loss : (k : ℝ) * (k - √(n : ℝ)) ≤ m := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), count,
      mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (sub_nonneg.mpr top.le)]
  have eq : (k : ℝ) ^ (-(5 / 8) : ℝ) = b / k := by
    rw [show (-(5 / 8) : ℝ) = 3 / 8 - 1 by norm_num, Real.rpow_sub_one pk.ne']
  change (k : ℝ) - side ⊤ n ≤ _
  rw [eq, ← mul_div_assoc, le_div_iff₀ pk]
  linarith only [bound, loss, hm, scale_le_count one (m := b) le_rfl]

/-- In particular, for one saved tile these bounds leave a gap between
the orders k^(-1) and k^(-5/8) for the side shortfall. -/
theorem one_deletion :
    ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (k : ℝ) - √((k ^ 2 - 1 : ℕ) : ℝ) ≤ k - side ⊤ (k ^ 2 - 1) ∧
      (k : ℝ) - side ⊤ (k ^ 2 - 1) ≤ C * (k : ℝ) ^ (-(5 / 8) : ℝ) := by
  obtain ⟨C, pc, bounds⟩ := few_deletions
  refine ⟨C, pc, ?_⟩
  filter_upwards [bounds, eventually_ge_atTop 1] with k h hk
  apply h 1 le_rfl
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)

end SquarePacking.SquareCovering
