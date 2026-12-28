module

public import SquarePacking.WastedSpace.Row.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Linear additions to a square grid -/

@[expose] public section
noncomputable section

open Filter Set Real
open scoped Topology

namespace SquarePacking.WastedSpace.Row

open FourAngles

def linearCount (α : ℝ) (k : ℕ) := k ^ 2 + ⌊α * k⌋₊

def excess (α : ℝ) (k : ℕ) := minimumSide (linearCount α k) - (k + α / 2)

/-- Rounding the number of tiles and expanding the area side together
cost at most 2/k. This also places the count strictly above k². -/
theorem linear_area {α : ℝ} (pa : 0 < α) (ha : α < 2) :
    ∀ᶠ k : ℕ in atTop, linearCount α k ∈ Ioc (k ^ 2) ((k + 1) ^ 2) ∧
      (k : ℝ) + α / 2 - √(linearCount α k) ∈ Icc (0 : ℝ) (2 / k) := by
  filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1 / α))] with k hk big
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  have pos : 1 ≤ ⌊α * k⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one]; exact (div_le_iff₀' pa).mp big)
  have up := Nat.floor_le (show 0 ≤ α * k by positivity)
  have count : linearCount α k ∈ Ioc (k ^ 2) ((k + 1) ^ 2) := by
    have le : ⌊α * k⌋₊ ≤ 2 * k := by
      exact_mod_cast up.trans (mul_le_mul_of_nonneg_right ha.le pk.le)
    unfold linearCount
    exact ⟨Nat.lt_add_of_pos_right pos,by nlinarith⟩
  refine ⟨count,?_⟩
  let x := √(linearCount α k)
  let y := (k : ℝ) + α / 2
  have area : x ^ 2 = (k : ℝ) ^ 2 + ⌊α * k⌋₊ := by
    unfold x linearCount
    rw [sq_sqrt (by positivity)]
    push_cast
    rfl
  have sq : y ^ 2 = (k : ℝ) ^ 2 + α * k + α ^ 2 / 4 := by unfold y; ring
  have gap : 0 ≤ y - x := sub_nonneg.mpr
    (le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by unfold y; positivity)
      (by linarith only [area,sq,up,sq_nonneg α]))
  refine ⟨gap,(le_div_iff₀ pk).mpr ?_⟩
  change (y - x) * k ≤ 2
  have sy : (k : ℝ) ≤ y + x := by unfold y x; linarith [sqrt_nonneg (linearCount α k)]
  linarith only [mul_le_mul_of_nonneg_left sy gap,area,sq,Nat.lt_floor_add_one (α * k),
    mul_le_mul_of_nonneg_right ha.le pa.le,ha]

theorem linear_limit {α : ℝ} (pa : 0 < α) (ha : α < 2) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) * excess α k) atTop
      (𝓝 (sideCoefficient * (1 - α / 2) ^ (2 / 5 : ℝ))) := by
  let d := fun k : ℕ => (k : ℝ) + α / 2 - √(linearCount α k)
  have area := linear_area pa ha
  have grow := tendsto_natCast_atTop_atTop (R := ℝ)
  have small : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop grow)
      (area.mono fun _ h => h.2.1) (area.mono fun _ h => h.2.2)
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp grow
  have err : Tendsto (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) * d k) atTop (𝓝 0) := by
    have zero := tiny.const_mul 2
    rw [mul_zero] at zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds zero
      (area.mono fun _ h => mul_nonneg (by positivity) h.2.1) ?_
    filter_upwards [area,eventually_ge_atTop 1] with k h hk
    have pk : 0 < (k : ℝ) := by exact_mod_cast hk
    apply (mul_le_mul_of_nonneg_left h.2.2
      (by positivity : 0 ≤ (k : ℝ) ^ (2 / 5 : ℝ))).trans_eq
    rw [Function.comp_apply,← mul_div_assoc,mul_comm _ (2 : ℝ),mul_div_assoc,
      show -(3 / 5 : ℝ) = 2 / 5 - 1 by norm_num,rpow_sub pk,rpow_one]
  have gap : Tendsto (fun k => gridGap (linearCount α k)) atTop (𝓝 (1 - α / 2)) := by
    have h := small.const_add (1 - α / 2)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [area] with k a
    rw [row_gap a.1]
    unfold d
    ring
  have estimate : Tendsto (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) *
      (minimumSide (linearCount α k) - √(linearCount α k)) -
      sideCoefficient * gridGap (linearCount α k) ^ (2 / 5 : ℝ)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [row_side (half_pos he),area] with k b h
    rw [Real.dist_eq,sub_zero]
    exact (b _ h.1).trans_lt (half_lt_self he)
  have term := (gap.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 5))).const_mul sideCoefficient
  have total := (estimate.add term).sub err
  rw [zero_add,sub_zero] at total
  apply total.congr
  intro k
  unfold excess d
  ring

end SquarePacking.WastedSpace.Row
