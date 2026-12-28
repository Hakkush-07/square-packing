module

public import SquarePacking.WastedSpace.FourAngles.Schedule
public import SquarePacking.WastedSpace.Staircase.Height
import Mathlib.Tactic.Linarith

/-! # Reciprocal slopes and the prescribed margin -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

/-- The same margin is available to the ordinary and reset layers. -/
def slack (t : ℝ) := t ^ (3 / 4 : ℝ) + 2 * t

theorem slack_bounds {t : ℝ} (ht : 0 < t) (small : t ≤ 1 / 100000000) :
    slack t ∈ Icc (100 * t) (1 / 100) := by
  have eq : (t ^ (3 / 4 : ℝ)) ^ 4 = t ^ 3 := by
    rw [← Real.rpow_mul_natCast ht.le, show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  have lo : 100 * t ≤ t ^ (3 / 4 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_right small (pow_nonneg ht.le 3)]
  have hi : t ^ (3 / 4 : ℝ) ≤ 1 / 1000 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by norm_num)
    rw [eq]
    linarith only [pow_le_pow_left₀ ht.le small 3]
  unfold slack
  constructor <;> linarith

/-- Every integer m in this range gives a frame satisfying the size and
margin hypotheses of the ordinary layer theorems. -/
theorem reciprocal_frame (m : ℕ) (large : 100000000 ≤ m) :
    ∃ f : Frame, f.m = m ∧ f.t = 1 / m ∧ f.t * f.m = 1 ∧
      slack f.t ∈ Icc (100 * f.t) (1 / 100) := by
  have h : (100000000 : ℝ) ≤ m := by exact_mod_cast large
  have mp : 0 < (m : ℝ) := by linarith
  have tp : 0 < 1 / (m : ℝ) := one_div_pos.mpr mp
  have small : 1 / (m : ℝ) ≤ 1 / 100000000 := (div_le_iff₀ mp).mpr (by linarith)
  let f := Frame.ofSlope _ tp (by linarith)
  have size : f.m = m := by
    change ⌈1 / (1 / (m : ℝ))⌉₊ = m
    simp
  refine ⟨f, size, rfl, ?_, slack_bounds tp small⟩
  rw [size]
  exact one_div_mul_cancel mp.ne'

end SquarePacking.WastedSpace.FourAngles
