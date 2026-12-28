module

public import SquarePacking.WastedSpace.FourAngles.Trial
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Grid and four-orientation estimates on the same waste scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Real Filter FourAngles
open scoped Topology

theorem grid_bound (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    orientationWaste 4 (k + r) ≤ 2 * k * r + r ^ 2 := by
  have h := grid_le_orientationPackingNumber (j := 4) (by decide)
    (le_add_of_nonneg_right hr : (k : ℝ) ≤ k + r)
  have h' : (k : ℝ) ^ 2 ≤ orientationPackingNumber 4 (k + r) := by exact_mod_cast h
  unfold orientationWaste
  linarith

theorem grid_scale {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    2 * (r * (k : ℝ) ^ (2 / 5 : ℝ)) * (k : ℝ) ^ (3 / 5 : ℝ) = 2 * k * r := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [mul_assoc, mul_assoc, ← rpow_add kp, show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num, rpow_one]
  ring

/-- Uniform in the entire row. Choosing the trial scale at k avoids a change
of normalization as the fractional part varies. -/
theorem upper {k : ℕ} {r : ℝ} (hk : 32 * 512 ^ 20 ≤ k) (hr : 0 ≤ r) (hu : r ≤ 1) :
    orientationWaste 4 (k + r) / (k : ℝ) ^ (3 / 5 : ℝ) ≤
      2 * min (r * (k : ℝ) ^ (2 / 5 : ℝ)) (sideCoefficient * (1 - r) ^ (2 / 5 : ℝ)) +
        29130 * (k : ℝ) ^ (-(1 / 20) : ℝ) := by
  have h : 1 ≤ k := by omega
  have km : 1 ≤ (k : ℝ) := by exact_mod_cast h
  have kp := zero_lt_one.trans_le km
  rw [div_le_iff₀ (by positivity), add_mul, mul_assoc 29130, ← rpow_add kp,
    show -(1 / 20 : ℝ) + 3 / 5 = 11 / 20 by norm_num,
    mul_min_of_nonneg _ _ (by norm_num), min_mul_of_nonneg _ _ (by positivity),
    ← min_add_add_right, grid_scale h]
  apply le_min
  · have small : r ^ 2 ≤ 1 := pow_le_one₀ hr hu
    linarith only [small, grid_bound k hr, one_le_rpow km (by norm_num : (0 : ℝ) ≤ 11 / 20)]
  rcases hu.eq_or_lt with eq | lt
  · have g := grid_le_orientationPackingNumber (j := 4) (by decide)
      (show ((k + 1 : ℕ) : ℝ) ≤ k + r by push_cast; rw [eq])
    have sq : ((k : ℝ) + 1) ^ 2 ≤ orientationPackingNumber 4 (k + r) := by exact_mod_cast g
    apply le_trans (b := (0 : ℝ))
    · unfold orientationWaste
      rw [eq] at sq ⊢
      linarith
    · have : 0 ≤ 1 - r := sub_nonneg.mpr hu
      unfold sideCoefficient
      positivity
  have d := sub_pos.mpr lt
  have u : 1 - r ≤ 1 := by linarith
  have e := trial_waste k (X := k) (by exact_mod_cast hk)
    (le_add_of_nonneg_right hr) (add_le_add_right hu _)
    (by ring : (k : ℝ) + r = k + 1 - (1 - r)) d le_rfl u
  rw [twice_coefficient d.le] at e
  have small := rpow_le_one d.le u (by norm_num : (0 : ℝ) ≤ 9 / 20)
  have root : √(k : ℝ) ≤ (k : ℝ) ^ (11 / 20 : ℝ) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le km (by norm_num)
  linarith only [root, e, mul_le_mul_of_nonneg_right small
    (show 0 ≤ (k : ℝ) ^ (11 / 20 : ℝ) by positivity)]

variable {r : ℕ → ℝ} {c : ℝ}

theorem shift_zero (scale : Tendsto (fun k => r k * (k : ℝ) ^ (2 / 5 : ℝ)) atTop (𝓝 c)) :
    Tendsto r atTop (𝓝 0) := by
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have prod := scale.mul small
  rw [mul_zero] at prod
  apply prod.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  simp only [Function.comp_apply, mul_assoc, ← rpow_add kp, add_neg_cancel, rpow_zero, mul_one]

/-- The construction error and the effect of the fractional part both vanish. -/
theorem eventual_upper (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (scale : Tendsto (fun k => r k * (k : ℝ) ^ (2 / 5 : ℝ)) atTop (𝓝 c))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, orientationWaste 4 (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ) ≤
      2 * min c sideCoefficient + ε := by
  have shift := shift_zero scale
  have factor : Tendsto (fun k => sideCoefficient * (1 - r k) ^ (2 / 5 : ℝ))
      atTop (𝓝 sideCoefficient) := by
    simpa using ((shift.const_sub 1).rpow_const
      (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 5))).const_mul sideCoefficient
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have bound := ((scale.min factor).const_mul 2).add (small.const_mul 29130)
  rw [mul_zero, add_zero] at bound
  filter_upwards [eventually_ge_atTop (32 * 512 ^ 20), hr, shift.eventually_le_const zero_lt_one,
    bound.eventually_le_const (lt_add_of_pos_right _ he)] with k hk h u b
  exact (upper hk h u).trans b

end SquarePacking.WastedSpace.Transition
