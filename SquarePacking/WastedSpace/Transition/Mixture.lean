module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Minimum
public import SquarePacking.WastedSpace.FourAngles.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of a wrapped fraction in one or both directions -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Real FourAngles SharpWaste.Spans

/-- In units of twice the waste scale, the mean inclination costs `2*p*t`.
The two spans have the same price whatever positive fraction `p` they serve.
Rescale the optimizer of the fixed-fraction problem to keep the sharp power. -/
theorem weighted_minimum {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    2 * sideCoefficient * p ^ (3 / 5 : ℝ) ≤ 2 * p * t + 16 * √2 / (√t) ^ 3 := by
  have base := (SharpWaste.Spans.minimum (by norm_num : (0 : ℝ) < 1)
    (mul_pos (rpow_pos_of_pos hp (2 / 5 : ℝ)) ht)).1
  unfold coefficientAt directionalCost at base
  rw [sub_zero, twice_coefficient zero_le_one, one_rpow, mul_one, mul_one,
    sqrt_mul (by positivity), mul_pow, sqrt_eq_rpow (p ^ (2 / 5 : ℝ)), ← rpow_mul hp.le,
    ← rpow_mul_natCast hp.le,
    show (2 / 5 : ℝ) * (1 / 2) * (3 : ℕ) = 3 / 5 by norm_num] at base
  have hp' := rpow_pos_of_pos hp (3 / 5 : ℝ)
  apply (mul_le_mul_of_nonneg_right base hp'.le).trans_eq
  rw [add_mul, mul_comm (p ^ (3 / 5 : ℝ)) ((√t) ^ 3), ← div_div, div_mul_cancel₀ _ hp'.ne']
  have prod : p ^ (2 / 5 : ℝ) * p ^ (3 / 5 : ℝ) = p := by
    rw [← rpow_add hp, show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num, rpow_one]
  linear_combination 2 * t * prod

/-- The span comparison holds strictly above the mean threshold. This
form also handles zero bulk cost without taking an inverse at zero. -/
theorem directional_bound {p B T : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ B) (ht : 0 ≤ T)
    (spans : ∀ t : ℝ, 0 < t → B < 2 * p * t → 16 * √2 / (√t) ^ 3 ≤ T) :
    2 * sideCoefficient * p ^ (3 / 5 : ℝ) ≤ B + T := by
  rcases hp.eq_or_lt with eq | pos
  · rw [← eq, zero_rpow (by norm_num : (3 / 5 : ℝ) ≠ 0), mul_zero]
    exact add_nonneg hb ht
  refine le_of_forall_pos_le_add fun ε he => ?_
  let t := (B + ε) / (2 * p)
  have tp : 0 < t := by unfold t; positivity
  have eq : 2 * p * t = B + ε := mul_div_cancel₀ _ (by positivity)
  linarith only [weighted_minimum pos tp, eq, spans t tp (by linarith only [eq,he])]

/-- Two directions spend disjoint parts of a single angular budget. -/
theorem angular_bound {p q B D T U S W ε : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (ht : 0 ≤ T) (hu : 0 ≤ U)
    (h : ∀ t : ℝ, 0 < t → B < 2 * p * t → 16 * √2 / (√t) ^ 3 ≤ T)
    (v : ∀ t : ℝ, 0 < t → D < 2 * q * t → 16 * √2 / (√t) ^ 3 ≤ U)
    (budget : B + T + D + U ≤ 2 * (W - S + ε)) :
    S + sideCoefficient * (p ^ (3 / 5 : ℝ) + q ^ (3 / 5 : ℝ)) ≤ W + ε ∧
    S + sideCoefficient * (p + q) ≤ W + ε := by
  have bound : S + sideCoefficient * (p ^ (3 / 5 : ℝ) + q ^ (3 / 5 : ℝ)) ≤ W + ε := by
    linarith only [budget, directional_bound hp.1 hb ht h, directional_bound hq.1 hd hu v]
  refine ⟨bound, le_trans ?_ bound⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ sideCoefficient by unfold sideCoefficient; positivity)
  exact add_le_add (self_le_rpow_of_le_one hp.1 hp.2 (by norm_num))
    (self_le_rpow_of_le_one hq.1 hq.2 (by norm_num))

/-- A linear cost in the total wrapped fraction suffices for the transition.
The second estimate tracks the unreserved waste below the crossover. -/
theorem lower_and_remainder {c p A S W ε : ℝ} (hc : 0 ≤ c)
    (lo : 0 ≤ p) (hi : p ≤ 2)
    (slit : c * (2 - p) ≤ S + ε) (angular : S + A * p ≤ W + ε) :
    2 * min c A ≤ W + 2 * ε ∧
    (c < A → W ≤ 2 * c + ε → (A - c) * (W - S) ≤ (2 * A + c) * ε) := by
  constructor
  · rcases le_total c A with le | le
    · rw [min_eq_left le]
      linarith only [slit, angular, mul_le_mul_of_nonneg_right le lo]
    rw [min_eq_right le]
    linarith only [slit, angular, mul_le_mul_of_nonneg_right le (sub_nonneg.mpr hi)]
  intro gap grid
  have wrapped : (A - c) * p ≤ 3 * ε := by linarith
  have outside : W - S ≤ c * p + 2 * ε := by linarith
  linarith only [mul_le_mul_of_nonneg_left wrapped hc,
    mul_le_mul_of_nonneg_left outside (sub_nonneg.mpr gap.le)]

end SquarePacking.WastedSpace.Transition
