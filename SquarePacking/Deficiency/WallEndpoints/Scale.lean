module

public import SquarePacking.Deficiency.PhysicalWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing scales in the endpoint estimate

In particular the exceptional area divided by E² is at most C/(3U).
The geometric width bound includes the extra two short lengths. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope PhysicalWindows

open Filter

theorem scales {α γ ε : ℝ} (pa : 0 < α) (pg : 0 < γ) (tol : 0 < ε)
    (k : ℝ) (C : ℝ) :
    ∀ᶠ E : ℝ in atTop,
      let δ := E ^ (-1 / 12 : ℝ)
      let e := E ^ (-1 / 3 : ℝ)
      let W := E ^ (1 / 8 : ℝ)
      let U := E ^ (1 / 9 : ℝ)
      let β := E ^ (-1 / 8 : ℝ)
      0 < E ∧ 0 < δ ∧ δ ≤ Real.pi / 8 ∧ 0 < e ∧ e ≤ 1 ∧ 0 < U ∧
      12 ≤ U ∧ 22 ≤ γ * U ∧ 3 * U ≤ 1 / e ∧ W + 2 * U + β ≤ 10 / e ∧
      (k + α) * e ≤ δ / 2 ∧ (k + α) ^ 2 * e ≤ α ∧ 2 * Real.pi * k * e * U ≤ 1 ∧
      4 * Real.pi * k ^ 2 * e * U ≤ α ∧ C * E / (3 * U * e ^ 3) ≤ ε * E ^ 2 := by
  have small (r t : ℝ) (hr : r < 0) {a : ℝ} (ha : 0 < a) :
      ∀ᶠ E : ℝ in atTop, t * E ^ r ≤ a := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).const_mul t
    rw [neg_neg, mul_zero] at h
    exact h.eventually (ge_mem_nhds ha)
  have big := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 9)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    small (-1 / 12) 1 (by norm_num) (by positivity : 0 < Real.pi / 8),
    big.eventually_ge_atTop 12, (big.const_mul_atTop pg).eventually_ge_atTop 22,
    small (-2 / 9) 3 (by norm_num) zero_lt_one,
    small (-1 / 4) (k + α) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2),
    small (-1 / 3) ((k + α) ^ 2) (by norm_num) pa,
    small (-2 / 9) (2 * Real.pi * k) (by norm_num) zero_lt_one,
    small (-2 / 9) (4 * Real.pi * k ^ 2) (by norm_num) pa,
    (big.const_mul_atTop (by positivity : 0 < 3 * ε)).eventually_ge_atTop C]
    with E one hd hu pad short cut tiny speed loss cost
  have pE : 0 < E := by linarith
  have pe := Real.rpow_pos_of_pos pE (-1 / 3 : ℝ)
  have pd := Real.rpow_pos_of_pos pE (-1 / 12 : ℝ)
  have pu := Real.rpow_pos_of_pos pE (1 / 9 : ℝ)
  have eq : E ^ (-1 / 3 : ℝ) * E ^ (1 / 9 : ℝ) = E ^ (-2 / 9 : ℝ) := by
    rw [← Real.rpow_add pE]
    norm_num
  have le : E ^ (1 / 8 : ℝ) ≤ 1 / E ^ (-1 / 3 : ℝ) := by
    rw [one_div (E ^ (-1 / 3 : ℝ)), ← Real.rpow_neg pE.le]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  refine ⟨pE, pd, by simpa using hd, pe, Real.rpow_le_one_of_one_le_of_nonpos one
    (by norm_num), pu, hu, pad, ?_, ?_, ?_, tiny, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ pe, mul_assoc, mul_comm (E ^ (1 / 9 : ℝ)), eq]
    exact short
  · have a := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1 / 9 : ℝ) ≤ 1 / 8)
    have b := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (-1 / 8 : ℝ) ≤ 1 / 8)
    rw [show 10 / E ^ (-1 / 3 : ℝ) = 10 * (1 / E ^ (-1 / 3 : ℝ)) by ring]
    linarith only [a, b, le, pu]
  · have div : E ^ (-1 / 3 : ℝ) / E ^ (-1 / 12 : ℝ) = E ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_sub pE]
      norm_num
    rw [← div, ← mul_div_assoc, div_le_iff₀ pd] at cut
    linarith
  · rw [mul_assoc _ (E ^ (-1 / 3 : ℝ)), eq]
    exact speed
  · rw [mul_assoc _ (E ^ (-1 / 3 : ℝ)), eq]
    exact loss
  have cube : (E ^ (-1 / 3 : ℝ)) ^ 3 = E⁻¹ := by
    rw [← Real.rpow_mul_natCast pE.le]
    norm_num [Real.rpow_neg_one]
  rw [cube]
  change C ≤ 3 * ε * E ^ (1 / 9 : ℝ) at cost
  field_simp
  linarith

end SquarePacking.Deficiency.WallEndpoints
