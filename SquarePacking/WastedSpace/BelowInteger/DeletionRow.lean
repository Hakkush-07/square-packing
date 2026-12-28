module

public import SquarePacking.WastedSpace.BelowInteger.Side
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Area shortfall throughout an open row of counts
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open FourAngles Real

/-- The full open row suffices. With j² - m tiles the area side lies
between j - 1 and j. Rationalizing the gap gives a uniform squeeze. -/
theorem deletion_row {j m : ℕ} (hj : 2 ≤ j) (hm : 0 < m) (room : m + 1 < 2 * j) :
    let a := √((j ^ 2 - m : ℕ) : ℝ) - (↑(j - 1 : ℕ) : ℝ)
    a ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ (1 - a) * (2 * j) / m ∧
      (1 - a) * (2 * j) / m ≤ 1 / ((↑(j - 1 : ℕ) : ℝ) / j) := by
  intro a
  have le : m ≤ j ^ 2 := by nlinarith
  have j1 : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by omega)
  have pos : 0 < (m : ℝ) := by positivity
  have size : (m : ℝ) + 1 < 2 * j := by exact_mod_cast room
  have cast : (↑(j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  let x := √((j ^ 2 - m : ℕ) : ℝ)
  have sq : x ^ 2 = (j : ℝ) ^ 2 - m := by
    unfold x
    rw [sq_sqrt (by positivity),Nat.cast_sub le,Nat.cast_pow]
  have low : (j : ℝ) - 1 < x := by
    apply lt_of_pow_lt_pow_left₀ 2 (by unfold x; positivity)
    linarith only [sq,size]
  have high : x < j := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    linarith only [sq,pos]
  have eq : a = x - (j - 1) := by unfold a x; rw [cast]
  have diff : (1 - a) * ((j : ℝ) + x) = m := by rw [eq]; linarith only [sq]
  have gap : 0 < 1 - a := by linarith
  refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩
  · rw [one_le_div pos,← diff]
    exact mul_le_mul_of_nonneg_left (by linarith) gap.le
  rw [cast,one_div,inv_div]
  have pj : 0 < (j : ℝ) := by linarith
  rw [div_le_div_iff₀ pos (by linarith)]
  rw [← diff]
  linarith only [mul_le_mul_of_nonneg_left
    (show 2 * ((j : ℝ) - 1) ≤ (j : ℝ) + x by linarith) (mul_nonneg gap.le pj.le)]

theorem deletion_factor {j k m a : ℝ} (pj : 0 < j) (pk : 0 < k) (pm : 0 < m) (ha : a < 1) :
    (coefficientAt a / 2 * k ^ (-(2 / 5) : ℝ)) /
      (10 / 3 * (3 / 2 : ℝ) ^ (2 / 5 : ℝ) * m ^ (2 / 5 : ℝ) * j ^ (-(4 / 5) : ℝ)) =
    ((1 - a) * (2 * j) / m / (k / j)) ^ (2 / 5 : ℝ) := by
  have pa := sub_pos.mpr ha
  rw [Row.coefficient_eq ha.le,rpow_neg pk.le,rpow_neg pj.le,
    show j ^ (4 / 5 : ℝ) = j ^ (2 / 5 : ℝ) * j ^ (2 / 5 : ℝ) by
      rw [← rpow_add pj]; norm_num]
  unfold sideCoefficient
  rw [div_rpow (by positivity : 0 ≤ (1 - a) * (2 * j) / m) (by positivity),
    div_rpow (by positivity) pm.le,
    div_rpow pk.le pj.le,mul_rpow pa.le (by positivity),mul_rpow (by norm_num) pj.le,
    div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

theorem deletion_scale {j k m a : ℝ} (pj : 0 < j) (pk : 0 < k) (pm : 0 < m) :
    m / j ^ (4 / 7 : ℝ) * (((1 - a) * (2 * j) / m / 2) * (k / j) ^ (3 / 7 : ℝ)) =
      (1 - a) * k ^ (3 / 7 : ℝ) := by
  have eq : j ^ (4 / 7 : ℝ) * j ^ (3 / 7 : ℝ) = j := by
    rw [← rpow_add pj,show (4 / 7 : ℝ) + 3 / 7 = 1 by norm_num,rpow_one]
  rw [div_rpow pk.le pj.le]
  field_simp
  rw [mul_comm (j ^ (4 / 7 : ℝ)),mul_assoc,eq]

end SquarePacking.WastedSpace.BelowInteger
