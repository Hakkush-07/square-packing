module

public import SquarePacking.SquareCovering.Sharp.Fractions
public import SquarePacking.SquareCovering.Strict
import Mathlib.Tactic.Linarith

/-! # The sharp cost of a strict enlargement of an integer square -/

@[expose] public section
noncomputable section

open Filter Set Asymptotics
open scoped Topology

namespace SquarePacking.SquareCovering

/-- The minimum number of extra tiles for a strict enlargement has the
full covering coefficient. The interval of optimal shifts may depend on k. -/
theorem extra_limit :
    Tendsto (fun k : ℕ => extra ⊤ k / (k : ℝ) ^ (3 / 5 : ℝ)) atTop (𝓝 Sharp.coefficient) := by
  choose d pos stable using enlargement_stable (b := ⊤) le_top
  let r (k : ℕ) := min (d k) (1 / (k : ℝ))
  have cap (k : ℕ) : r k ≤ 1 / (k : ℝ) := min_le_right ..
  have row : ∀ᶠ k in atTop, r k ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have big : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have pk := zero_lt_one.trans_le big
    exact ⟨lt_min (pos k) (one_div_pos.mpr pk), (cap k).trans ((div_le_one pk).mpr big)⟩
  have grow := tendsto_natCast_atTop_atTop (R := ℝ)
  have small : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop grow)
      (row.mono fun _ h => h.1.le) (Eventually.of_forall cap)
  have cost := moving_fraction_excess_limit row small
  rw [sub_zero, Real.one_rpow, mul_one] at cost
  -- The area added by this choice is at most three.
  have err := (tendsto_const_nhds (x := (3 : ℝ))).div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp grow)
  have upper := cost.add err
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' cost upper
  · filter_upwards [row] with k hk
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [excess, stable k _ ⟨hk.1, min_le_left ..⟩, extra]
    exact sub_le_sub_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right hk.1.le) 2) _
  filter_upwards [row, grow.eventually (eventually_gt_atTop 0)] with k hk pk
  rw [Function.comp_apply, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [excess, stable k _ ⟨hk.1, min_le_left ..⟩, extra]
  nlinarith only [(le_div_iff₀ pk).mp (cap k), pow_le_one₀ hk.1.le hk.2 (n := 2)]

/-- The count is measured above the exact grid of k² tiles. -/
theorem extra_asymptotic :
    extra ⊤ ~[atTop] (fun k : ℕ => Sharp.coefficient * (k : ℝ) ^ (3 / 5 : ℝ)) :=
  Sharp.equivalent_of_limit Sharp.coefficient_pos extra_limit

end SquarePacking.SquareCovering
