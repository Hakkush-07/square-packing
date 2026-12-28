module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Sizes of the tile and travel exceptions -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real Filter

variable {x p a C M W E A τ η R : ℝ}

/-- The area of the comparison failure is of order x^24. -/
def bitScale (C M a : ℝ) :=
  2 * M + (diskArea 10).toReal * M * (4 * C) / (√(2 * a) / 2)

theorem bit_scale (hx : 1 ≤ x) (pp : 0 < p) (pa : 0 < a) (pc : 0 < C)
    (nm : 0 ≤ M) (tilt : √(2 * a) / 2 ≤ p * x ^ 6) (waste : W ≤ M * x ^ 18) :
    bitCost C p W ≤ bitScale C M a * x ^ 24 := by
  have px := zero_lt_one.trans_le hx
  unfold bitCost bitScale
  rw [add_mul]
  apply add_le_add
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (waste.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 18 ≤ 24)) nm)) zero_le_two
  have lt : (0 : ℝ) < √(2 * a) / 2 := by positivity
  rw [div_div_eq_mul_div,div_le_iff₀ pp,div_mul_eq_mul_div,div_mul_eq_mul_div,
      le_div_iff₀ lt]
  calc
    _ ≤ (diskArea 10).toReal * (M * x ^ 18) * (4 * C) * (p * x ^ 6) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left waste ENNReal.toReal_nonneg) (by positivity)) lt.le).trans ?_
      exact mul_le_mul_of_nonneg_left tilt (by positivity)
    _ = _ := by ring

def testScale (E A τ R : ℝ) := 10 * E + 3 * A / τ + 4 * R * E

/-- Use radius R x^12 with absolute spacing error 2 x^11.
The exceptional length outside the extra tests is O(x^19). -/
theorem observation_scale (hx : 1 ≤ x) (ne : 0 ≤ E) (na : 0 ≤ A) (pt : 0 < τ)
    (pn : 0 < η) (large : 2 * testScale E A τ R / η ≤ x) :
    observationCost (E * x ^ 18) (A * x ^ 24) (τ * x ^ 12)
      (R * x ^ 12) (x ^ 11) (η * x ^ 24 / 4) + η * x ^ 24 / 4 ≤ η * x ^ 24 := by
  have px := zero_lt_one.trans_le hx
  have cost : observationCost (E * x ^ 18) (A * x ^ 24) (τ * x ^ 12)
      (R * x ^ 12) (x ^ 11) (η * x ^ 24 / 4) =
      10 * E * x ^ 18 + 3 * A / τ * x ^ 12 + 4 * R * E * x ^ 19 + η * x ^ 24 / 4 := by
    unfold observationCost
    field_simp
    ring
  rw [cost]
  have scaled := mul_le_mul_of_nonneg_right ((div_le_iff₀ pn).mp large) (pow_nonneg px.le 19)
  unfold testScale at scaled
  linarith only [scaled,mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 18 ≤ 19)) (by positivity : 0 ≤ 10 * E),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 12 ≤ 19))
      (by positivity : 0 ≤ 3 * A / τ),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 20 ≤ 24)) pn.le]

end SquarePacking.WastedSpace.SharpWaste.Gap
