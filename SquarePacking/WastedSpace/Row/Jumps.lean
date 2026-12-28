module

public import SquarePacking.WastedSpace.Row.Inverse
public import SquarePacking.WastedSpace.Transition
import Mathlib.Tactic.Linarith

/-! # The unique largest jump in a sufficiently large row -/

@[expose] public section
noncomputable section

open Filter Set Real
open scoped Topology

namespace SquarePacking.WastedSpace.Row

open FourAngles

/-- The cost of increasing a request from n tiles to n+1. -/
def jump (n : ℕ) : ℝ := minimumSide (n + 1) - minimumSide n

theorem first_jump :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) * jump (k ^ 2)) atTop
      (𝓝 sideCoefficient) := by
  simpa only [jump,minimumSide_sq] using first_extra_limit

/-- Inside the row, the leading correction decreases. Only the area
increment and the two uniform errors can contribute to a positive jump. -/
theorem later_jumps {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ioo (k ^ 2) ((k + 1) ^ 2),
      (k : ℝ) ^ (2 / 5 : ℝ) * jump n < ε := by
  have q : 0 < ε / 4 := by positivity
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [row_side q,tiny.eventually_lt_const q,eventually_ge_atTop 1]
    with k bounds small hk
  intro n h
  have hn : n ∈ Ioc (k ^ 2) ((k + 1) ^ 2) := ⟨h.1,h.2.le⟩
  have hn' : n + 1 ∈ Ioc (k ^ 2) ((k + 1) ^ 2) := ⟨Nat.lt_succ_of_lt h.1,h.2⟩
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  have grow : √(n : ℝ) ≤ √(↑(n + 1) : ℝ) := sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
  have dec : gridGap (n + 1) ≤ gridGap n := by
    rw [row_gap hn',row_gap hn]
    exact sub_le_sub_left grow _
  have price := mul_le_mul_of_nonneg_left
    (rpow_le_rpow (gap_bounds _).1 dec (by norm_num : (0 : ℝ) ≤ 2 / 5))
    (show 0 ≤ sideCoefficient by unfold sideCoefficient; positivity)
  have step : √(↑(n + 1) : ℝ) - √n ≤ 1 / (k : ℝ) := by
    apply (le_div_iff₀ pk).mpr
    have le : (k : ℝ) ≤ √(↑(n + 1) : ℝ) + √n :=
      (roots hn).1.le.trans (le_add_of_nonneg_left (by positivity))
    have eq := sq_sqrt (Nat.cast_nonneg (α := ℝ) (n + 1))
    have one : (↑(n + 1) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    linarith only [eq,one,sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left le (sub_nonneg.mpr grow)]
  have paid := mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ (k : ℝ) ^ (2 / 5 : ℝ))
  rw [← mul_div_assoc,mul_one,show (k : ℝ) ^ (2 / 5 : ℝ) / k =
    (k : ℝ) ^ (-(3 / 5) : ℝ) by
      rw [show -(3 / 5 : ℝ) = 2 / 5 - 1 by norm_num,rpow_sub pk,rpow_one]] at paid
  change (k : ℝ) ^ (-(3 / 5) : ℝ) < ε / 4 at small
  unfold jump
  linarith only [(abs_le.mp (bounds _ hn)).1,(abs_le.mp (bounds _ hn')).2,price,paid,small,pe]

/-- The comparison includes the last step into the next perfect square. -/
theorem largest_jump :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ioo (k ^ 2) ((k + 1) ^ 2), jump n < jump (k ^ 2) := by
  have pc : 0 < sideCoefficient := by unfold sideCoefficient; positivity
  filter_upwards [first_jump.eventually_const_lt (half_lt_self pc),later_jumps (half_pos pc),
    eventually_ge_atTop 1] with k high low hk
  intro n hn
  exact lt_of_mul_lt_mul_left ((low n hn).trans high) (by positivity)

end SquarePacking.WastedSpace.Row
