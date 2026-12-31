module

public import SquarePacking.SquareCovering.Sharp.Limits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Covering excess along a sequence of fractional parts -/

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace SquarePacking.SquareCovering

namespace Sharp

theorem row_gap {k : ℕ} {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (⌈(k : ℝ) + r⌉₊ : ℝ) - (k + r) = 1 - r := by
  have h : ⌈(k : ℝ) + r⌉₊ = k + 1 := by
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    exact ⟨lt_add_of_pos_right _ hr.1, add_le_add_right hr.2 _⟩
  rw [h, Nat.cast_add, Nat.cast_one]
  ring

theorem fraction_scale {r : ℕ → ℝ} (hr : ∀ᶠ k in atTop, r k ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => (k : ℝ) + r k) atTop atTop ∧
    Tendsto (fun k : ℕ => (((k : ℝ) + r k) / k) ^ (3 / 5 : ℝ)) atTop (𝓝 1) := by
  have grow := tendsto_natCast_atTop_atTop (R := ℝ)
  constructor
  · exact tendsto_atTop_mono' _ (hr.mono fun k h => le_add_of_nonneg_right h.1.le) grow
  have frac : Tendsto (fun k : ℕ => r k / (k : ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop grow)
    · exact hr.mono fun k h => div_nonneg h.1.le (Nat.cast_nonneg _)
    · exact hr.mono fun k h => div_le_div_of_nonneg_right h.2 (Nat.cast_nonneg _)
  have lim := ((tendsto_const_nhds (x := (1 : ℝ))).add frac).rpow_const
    (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 5))
  rw [add_zero, Real.one_rpow] at lim
  apply lim.congr'
  filter_upwards [grow.eventually (eventually_gt_atTop 0)] with k hk
  rw [add_div, div_self hk.ne']

/-- Convert a positive limit on the waste scale to an asymptotic equivalent. -/
theorem equivalent_of_limit {f : ℕ → ℝ} {a : ℝ} (pa : 0 < a)
    (h : Tendsto (fun k : ℕ => f k / (k : ℝ) ^ (3 / 5 : ℝ)) atTop (𝓝 a)) :
    f ~[atTop] (fun k : ℕ => a * (k : ℝ) ^ (3 / 5 : ℝ)) := by
  apply isEquivalent_of_tendsto_one
  have lim := h.div_const a
  rw [div_self pa.ne'] at lim
  exact lim.congr (fun k => (div_mul_eq_div_div_swap ..).symm)

end Sharp

/-- Positive shifts tending to zero give the full coefficient. The other
endpoint is included too, with limiting coefficient zero. -/
theorem moving_fraction_excess_limit {r : ℕ → ℝ} {c : ℝ}
    (hr : ∀ᶠ k in atTop, r k ∈ Ioc (0 : ℝ) 1) (lim : Tendsto r atTop (𝓝 c)) :
    Tendsto (fun k : ℕ => excess ⊤ (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) atTop
      (𝓝 (Sharp.coefficient * (1 - c) ^ (2 / 5 : ℝ))) := by
  obtain ⟨grow, scale⟩ := Sharp.fraction_scale hr
  have err := sharp_additive.tendsto_div_nhds_zero.comp grow
  have gap := ((tendsto_const_nhds (x := (1 : ℝ))).sub lim).rpow_const
    (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 5))
  have h := (err.add (gap.const_mul Sharp.coefficient)).mul scale
  rw [zero_add, mul_one] at h
  apply h.congr'
  filter_upwards [hr, eventually_gt_atTop 0] with k hk pk
  have pl : 0 < (k : ℝ) + r k := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hk.1
  simp only [Function.comp_apply, Sharp.row_gap hk, Real.div_rpow pl.le (Nat.cast_nonneg _)]
  field_simp
  ring

/-- The row normalization also gives a relative limit when the shortfall
can shrink but stays above the last transition scale. -/
theorem fraction_excess_relative {r : ℕ → ℝ} (hr : ∀ᶠ k in atTop, r k ∈ Ioo (0 : ℝ) 1)
    (apart : Tendsto (fun k => (1 - r k) * (k : ℝ) ^ (3 / 7 : ℝ)) atTop atTop) :
    Tendsto (fun k => excess ⊤ (k + r k) /
      ((1 - r k) ^ (2 / 5 : ℝ) * (k : ℝ) ^ (3 / 5 : ℝ))) atTop (𝓝 Sharp.coefficient) := by
  obtain ⟨grow, scale⟩ := Sharp.fraction_scale (hr.mono fun _ h => Ioo_subset_Ioc_self h)
  have h := sharp_relative grow (by
    apply tendsto_atTop_mono' _ _ apart
    filter_upwards [hr] with k hk
    rw [Sharp.row_gap (Ioo_subset_Ioc_self hk)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (le_add_of_nonneg_right hk.1.le) (by norm_num))
      (sub_nonneg.mpr hk.2.le))
  have lim := h.mul scale
  rw [mul_one] at lim
  apply lim.congr'
  filter_upwards [hr] with k hk
  have pl : 0 < (k : ℝ) + r k := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hk.1
  rw [Sharp.row_gap (Ioo_subset_Ioc_self hk), Real.div_rpow pl.le (Nat.cast_nonneg _),
    mul_comm _ ((1 - r k) ^ (2 / 5 : ℝ)), div_mul_eq_div_div, div_mul_eq_div_div]
  exact div_mul_div_cancel₀ (Real.rpow_pos_of_pos pl _).ne'

end SquarePacking.SquareCovering
