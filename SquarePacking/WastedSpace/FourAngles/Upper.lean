module

public import SquarePacking.WastedSpace.FourAngles.ScaledBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The four-orientation upper bound with the fractional part fixed -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

/-- Leading coefficient for a board whose fractional part is r. -/
def coefficientAt (r : ℝ) : ℝ := 10 / 3 * scaleFactor (1 - r) ^ (2/5 : ℝ)

theorem explicit_upper (k : ℕ) {r L : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (side : L = k + r) (large : 24 * (max 512 (4 / (1 - r))) ^ 20 ≤ L) :
    orientationWaste 4 L ≤ coefficientAt r * L ^ (3/5 : ℝ) +
      30000 * (L / scaleFactor (1 - r)) ^ (11/20 : ℝ) := by
  let Δ := 1-r
  let A := scaleFactor Δ
  let B := max 512 (4 / Δ)
  have dp : 0 < Δ := sub_pos.mpr hu
  have du : Δ ≤ 1 := sub_le_self _ hr
  have ap : 0 < A := factor_pos dp
  have ah : A ≤ 24 := by
    unfold A scaleFactor
    linarith only [du,mul_le_mul_of_nonneg_right factor_bounds_root.2 dp.le]
  have lp : 0 ≤ L := le_trans (by positivity) large
  let x := (L/A) ^ (1/20 : ℝ)
  have yp := div_nonneg lp ap.le
  have xp : 0 ≤ x := Real.rpow_nonneg yp _
  have e : x^20 = L/A := by
    unfold x
    rw [← Real.rpow_mul_natCast yp,show (1/20 : ℝ) * (20 : ℕ) = 1 by norm_num,Real.rpow_one]
  have bx : B ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : (20 : ℕ) ≠ 0) xp
    rw [e,le_div_iff₀ ap]
    exact (mul_comm _ _).le.trans
      ((mul_le_mul_of_nonneg_right ah (by positivity : 0 ≤ B^20)).trans large)
  have big : 512 ≤ x := (le_max_left ..).trans bx
  have size : 4 ≤ Δ*x^4 := by
    have a : 4 / Δ ≤ x := (le_max_right ..).trans bx
    have b : x ≤ x^4 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ x by linarith) (show 1 ≤ 4 by decide)
    rw [mul_comm]
    exact (div_le_iff₀ dp).mp (a.trans b)
  have eq : L = A*x^20 := by rw [e,mul_div_cancel₀ _ ap.ne']
  have bound := scaled_bound k dp du (show L = (k : ℝ)+1-Δ by unfold Δ; linarith) eq big size
  have lead : coefficientAt r * L ^ (3/5 : ℝ) = 10/3 * A * x^12 := by
    change 10/3 * A ^ (2/5 : ℝ) * L ^ (3/5 : ℝ) = _
    have y : x^12 = L ^ (3/5 : ℝ) / A ^ (3/5 : ℝ) := by
      unfold x
      rw [← Real.rpow_mul_natCast yp,show (1/20 : ℝ)*(12 : ℕ) = 3/5 by norm_num,
        Real.div_rpow lp ap.le]
    rw [y,← mul_div_assoc,eq_div_iff (Real.rpow_pos_of_pos ap _).ne']
    have z : A ^ (2/5 : ℝ) * A ^ (3/5 : ℝ) = A := by
      rw [← Real.rpow_add ap,show (2/5 : ℝ) + 3/5 = 1 by norm_num,Real.rpow_one]
    linear_combination 10/3 * L ^ (3/5 : ℝ) * z
  have err : x^11 = (L/A) ^ (11/20 : ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast yp,show (1/20 : ℝ)*(11 : ℕ) = 11/20 by norm_num]
  change orientationWaste 4 L ≤ coefficientAt r * L ^ (3/5 : ℝ) +
    30000 * (L / A) ^ (11/20 : ℝ)
  rw [lead,← err]
  exact bound

end SquarePacking.WastedSpace.FourAngles
