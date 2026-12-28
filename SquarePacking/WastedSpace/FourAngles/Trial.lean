module

public import SquarePacking.WastedSpace.FourAngles.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Converting the trial-side estimate into a packing of a prescribed count -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Real

/-- Half the coefficient of waste, with the shortfall factored out. -/
def sideCoefficient : ℝ := 10 / 3 * (3 : ℝ) ^ (2 / 5 : ℝ)

theorem twice_coefficient {R : ℝ} (rp : 0 ≤ R) :
    10 / 3 * scaleFactor R ^ (2 / 5 : ℝ) =
      2 * sideCoefficient * R ^ (2 / 5 : ℝ) := by
  have a : (12 * √2) ^ (2 / 5 : ℝ) = 2 * (3 : ℝ) ^ (2 / 5 : ℝ) := by
    suffices e : ((12 * √2) ^ (2 / 5 : ℝ)) ^ 5 =
        (2 * (3 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 by
      exact le_antisymm (le_of_pow_le_pow_left₀ (by decide) (by positivity) e.le)
        (le_of_pow_le_pow_left₀ (by decide) (by positivity) e.ge)
    rw [← rpow_mul_natCast (by positivity : 0 ≤ 12 * √2),mul_pow (2 : ℝ),
      ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
      show (2 / 5 : ℝ) * (5 : ℕ) = (2 : ℕ) by norm_num, rpow_natCast,rpow_natCast,
      mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold scaleFactor sideCoefficient
  rw [mul_rpow (by positivity : 0 ≤ 12 * √2) rp,a]
  ring

/-- At X = √n this is the excess side used in the large-count estimate. -/
def excess (X R : ℝ) :=
  sideCoefficient * R ^ (2 / 5 : ℝ) / X ^ (2 / 5 : ℝ) +
  14500 * R ^ (9 / 20 : ℝ) / X ^ (9 / 20 : ℝ) + 65 / X ^ (1 / 2 : ℝ)

private theorem balance {X : ℝ} (xp : 0 < X) (c a : ℝ) :
    X * (c / X ^ a) = c * X ^ (1 - a) := by
  rw [← mul_div_assoc,div_eq_iff (by positivity : X ^ a ≠ 0),mul_assoc,← rpow_add xp,
    sub_add_cancel,rpow_one,mul_comm]

theorem excess_area {X R : ℝ} (xp : 0 < X) (rp : 0 ≤ R) :
    2 * X * excess X R =
      10 / 3 * scaleFactor R ^ (2 / 5 : ℝ) * X ^ (3 / 5 : ℝ) +
      29000 * R ^ (9 / 20 : ℝ) * X ^ (11 / 20 : ℝ) + 130 * √X := by
  unfold excess
  rw [twice_coefficient rp,mul_assoc,mul_add,mul_add X,balance xp,balance xp,balance xp,
    show (1 : ℝ) - 2/5 = 3/5 by norm_num,show (1 : ℝ) - 9/20 = 11/20 by norm_num,
    show (1 : ℝ) - 1/2 = 1/2 by norm_num,sqrt_eq_rpow]
  ring

/-- The trial side either contains the next grid or is inside the same
integer interval. In the latter case its shortfall is bounded by R. -/
theorem trial_count {n : ℕ} {X : ℝ} (big : 32 * 512 ^ 20 ≤ X) (area : X ^ 2 = n) :
    let R := (⌈X⌉₊ : ℝ) - X
    n ≤ orientationPackingNumber 4 (X + excess X R) := by
  intro R
  have xp : 0 < X := by linarith
  have ceil := Nat.le_ceil X
  have rp : 0 ≤ R := sub_nonneg.mpr ceil
  have ru : R ≤ 1 := by unfold R; linarith [Nat.ceil_lt_add_one xp.le]
  have ep : 0 ≤ excess X R := by unfold excess sideCoefficient; positivity
  rcases le_or_gt (⌈X⌉₊ : ℝ) (X + excess X R) with grid | below
  · have sub : n ≤ ⌈X⌉₊ ^ 2 := by
      have h := pow_le_pow_left₀ xp.le ceil 2
      rw [area] at h
      exact_mod_cast h
    exact sub.trans (grid_le_orientationPackingNumber (by decide) grid)
  have cp : 1 ≤ ⌈X⌉₊ := Nat.ceil_pos.mpr xp
  have m : ((⌈X⌉₊ - 1 : ℕ) : ℝ) = (⌈X⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub cp,Nat.cast_one]
  let Δ := R - excess X R
  have dp : 0 < Δ := by unfold Δ R; linarith
  have split : X + excess X R = ((⌈X⌉₊ - 1 : ℕ) : ℝ) + 1 - Δ := by unfold Δ R; rw [m]; ring
  have w := trial_waste (⌈X⌉₊ - 1) big (le_add_of_nonneg_right ep)
    (by unfold R at ru; linarith) split dp (sub_le_self R ep) ru
  rw [← excess_area xp rp] at w
  unfold orientationWaste at w
  apply (Nat.cast_le (α := ℝ)).mp
  linarith only [area,w,sq_nonneg (excess X R)]

end SquarePacking.WastedSpace.FourAngles
