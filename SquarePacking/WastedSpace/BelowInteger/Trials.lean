module

public import SquarePacking.WastedSpace.BelowInteger.Correction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Controlling the coefficient on both sides of the predicted side length
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open FourAngles Real

theorem trial_cost {a v ε : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (nv : 0 ≤ v) (small : v ≤ ε * (1 - a)) (he : ε ∈ Ioo (0 : ℝ) 1) :
    a + v ∈ Ico (0 : ℝ) 1 ∧
    (1 - ε) * coefficientAt a ≤ coefficientAt (a + v) ∧
    coefficientAt (a + v) ≤ coefficientAt a := by
  have p := sub_pos.mpr ha.2
  have u := sub_pos.mpr he.2
  have far : (1 - ε) * (1 - a) ≤ 1 - (a + v) := by linarith only [small]
  have ok := (mul_pos u p).trans_le far
  have pos : 0 < 2 * sideCoefficient := by unfold sideCoefficient; positivity
  refine ⟨⟨add_nonneg ha.1.le nv,sub_pos.mp ok⟩,?_⟩
  rw [Row.coefficient_eq ha.2.le,Row.coefficient_eq (sub_pos.mp ok).le,mul_left_comm (1 - ε)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ pos.le
    have h := rpow_le_rpow (mul_nonneg u.le p.le) far (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [mul_rpow u.le p.le] at h
    exact (mul_le_mul_of_nonneg_right (self_le_rpow_of_le_one u.le
      (sub_le_self _ he.1.le) (by norm_num)) (by positivity)).trans h
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow ok.le (by linarith) (by norm_num)) pos.le

/-- The same relative estimates apply at either trial side, with the
coefficient compared to its value at the area side. -/
theorem trial_offset {K : ℕ → ℕ} {a : ℕ → ℝ} (grow : Tendsto K atTop atTop)
    (ha : ∀ᶠ i in atTop, a i ∈ Ioo (0 : ℝ) 1)
    (gap : Tendsto (fun i => (1 - a i) * (K i : ℝ) ^ (3 / 7 : ℝ)) atTop atTop)
    {u ε : ℝ} (nu : 0 ≤ u) (he : ε ∈ Ioo (0 : ℝ) 1) :
    let r := fun i => a i + u * correction (K i) (a i)
    (∀ᶠ i in atTop, r i ∈ Ico (0 : ℝ) 1) ∧
    Tendsto (fun i => (1 - r i) * (K i : ℝ) ^ (3 / 7 : ℝ)) atTop atTop ∧
    ∀ᶠ i in atTop, (1 - ε) * coefficientAt (a i) ≤ coefficientAt (r i) ∧
      coefficientAt (r i) ≤ coefficientAt (a i) := by
  intro r
  have tiny := (correction_small grow ha gap).const_mul u
  rw [mul_zero] at tiny
  have data : ∀ᶠ i in atTop, 0 ≤ u * correction (K i) (a i) ∧
      u * correction (K i) (a i) ≤ ε * (1 - a i) := by
    filter_upwards [ha,tiny.eventually_le_const he.1,grow.eventually (eventually_gt_atTop 0)]
      with i hi h hk
    rw [← mul_div_assoc] at h
    exact ⟨mul_nonneg nu (correction_pos (by positivity) hi.2).le,
      (div_le_iff₀ (sub_pos.mpr hi.2)).mp h⟩
  have tests := (ha.and data).mono fun i h => trial_cost h.1 h.2.1 h.2.2 he
  refine ⟨tests.mono fun i h => h.1,?_,tests.mono fun i h => h.2⟩
  apply tendsto_atTop_mono' _ _ (gap.const_mul_atTop (sub_pos.mpr he.2))
  filter_upwards [data] with i h
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold r; linarith only [h.2]) (by positivity)

end SquarePacking.WastedSpace.BelowInteger
