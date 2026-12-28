module

public import SquarePacking.WastedSpace.BelowInteger.Relative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The side correction is small compared with the distance to the next grid
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open FourAngles Real
open scoped Topology

/-- Predicted increase from the area side k + a. -/
def correction (k : ℕ) (a : ℝ) :=
  coefficientAt a / 2 * (k : ℝ) ^ (-(2 / 5) : ℝ)

theorem correction_pos {k : ℕ} {a : ℝ} (pk : 0 < (k : ℝ)) (ha : a < 1) :
    0 < correction k a := by
  rw [correction,Row.coefficient_eq ha.le]
  have := sub_pos.mpr ha
  unfold sideCoefficient
  positivity

theorem correction_area {k : ℕ} (pk : 0 < (k : ℝ)) (a : ℝ) :
    2 * k * correction k a = coefficientAt a * (k : ℝ) ^ (3 / 5 : ℝ) := by
  have h : (k : ℝ) * (k : ℝ) ^ (-(2 / 5) : ℝ) = (k : ℝ) ^ (3 / 5 : ℝ) := by
    calc
      _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(2 / 5) : ℝ) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add pk]; norm_num
  rw [← h,correction]
  ring

theorem correction_ratio {k : ℕ} {a : ℝ} (pk : 0 < (k : ℝ)) (ha : a < 1) :
    correction k a / (1 - a) =
      sideCoefficient / ((1 - a) * (k : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 5 : ℝ) := by
  have p := sub_pos.mpr ha
  rw [correction,Row.coefficient_eq ha.le,rpow_neg pk.le,mul_rpow p.le (by positivity),
    ← rpow_mul pk.le,show (2 / 3 : ℝ) * (3 / 5) = 2 / 5 by norm_num]
  field_simp
  rw [mul_assoc,← rpow_add p]
  norm_num

variable {K : ℕ → ℕ} {a : ℕ → ℝ}

/-- A fixed multiple of the correction is negligible compared with
the remaining gap. Both comparison sides stay in the original row. -/
theorem correction_small (grow : Tendsto K atTop atTop)
    (ha : ∀ᶠ i in atTop, a i ∈ Ioo (0 : ℝ) 1)
    (gap : Tendsto (fun i => (1 - a i) * (K i : ℝ) ^ (3 / 7 : ℝ)) atTop atTop) :
    Tendsto (fun i => correction (K i) (a i) / (1 - a i)) atTop (𝓝 0) := by
  have far : Tendsto (fun i => (1 - a i) * (K i : ℝ) ^ (2 / 3 : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ gap
    filter_upwards [ha,grow.eventually (eventually_ge_atTop 1)] with i hi pk
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast pk) (by norm_num)) (sub_nonneg.mpr hi.2.le)
  apply (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp far).const_div_atTop
    sideCoefficient).congr'
  filter_upwards [ha,grow.eventually (eventually_gt_atTop 0)] with i hi pk
  exact (correction_ratio (by positivity) hi.2).symm

end SquarePacking.WastedSpace.BelowInteger
