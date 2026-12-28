module

public import SquarePacking.WastedSpace.FourAngles.Train
public import SquarePacking.WastedSpace.FourAngles.Stacks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # An explicit triangular sum under the final tent -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

def capSlots (f : Frame) := ⌊f.m * eta f / repeats f⌋₊
def steep (f : Frame) := f.t * repeats f * (1 + down f)
def intercept (f : Frame) := (repeats f : ℝ) - steep f * (capSlots f + 1) - 2

variable (f : Frame)

theorem cap_slots : (capSlots f : ℝ) * repeats f ≤ f.m * eta f ∧
    f.m * eta f < (capSlots f + 1 : ℝ) * repeats f := by
  have a := div_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) f.m) (eta_pos f).le) (N_pos f).le
  exact ⟨(le_div_iff₀ (N_pos f)).mp (Nat.floor_le a),
    (div_lt_iff₀ (N_pos f)).mp (Nat.lt_floor_add_one _)⟩

theorem cap_size : (capSlots f : ℝ) ≤ f.m * eta f ^ 2 := by
  have a := mul_le_mul_of_nonneg_right (cap_slots f).1 (eta_pos f).le
  linarith only [a,mul_le_mul_of_nonneg_left (N_bounds f).1
    (Nat.cast_nonneg (α := ℝ) (capSlots f))]

theorem cap_fits : (capSlots f : ℝ) + 2 ≤ f.m := by
  linarith only [cap_size f, f.mlarge, mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (eta_pos f).le (eta_le f) 2) (Nat.cast_nonneg (α := ℝ) f.m)]

theorem N_budget (h : Scale f) : (repeats f : ℝ) ≤ f.m * eta f ^ 2 := by
  apply le_of_mul_le_mul_right _ (eta_pos f)
  have a := mul_le_mul_of_nonneg_left h.px (Nat.cast_nonneg (α := ℝ) f.m)
  unfold xi at a
  linarith only [a,f.mp,(N_bounds f).2]

theorem p_eta2 : f.p ≤ eta f ^ 2 := by
  have a := pow_le_pow_left₀ (eta_pos f).le (eta_le f) 2
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (eta f)),eta_fourth f,f.pp]

theorem cap_slope (h : Scale f) : steep f * capSlots f ≤ repeats f + 2 * eta f := by
  have a := mul_le_mul_of_nonneg_left (cap_slots f).1 f.ht.le
  have b : f.t * capSlots f * repeats f ≤ eta f := by
    linarith only [a,congrArg (fun x => x * eta f) h.tm]
  unfold steep
  linarith only [b,downE f,mul_le_mul_of_nonneg_left b (zero_lt_one.trans (down_pos f)).le]

theorem cap_count (h : Scale f) {v : ℝ} (vhi : v ≤ eta f + 5 * f.p) :
    f.m * v / 2 - 10 * f.m * eta f ^ 2 ≤
      capSlots f * intercept f + steep f * capSlots f * (capSlots f - (1 : ℝ)) / 2 := by
  have n := Nat.cast_nonneg (α := ℝ) (capSlots f)
  have m := Nat.cast_nonneg (α := ℝ) f.m
  have b := mul_le_mul_of_nonneg_right (cap_slope f h)
    (show 0 ≤ (capSlots f : ℝ)+3 by linarith)
  unfold intercept
  linarith only [b, (cap_slots f).2, cap_size f, N_budget f h,
    mul_le_mul_of_nonneg_left vhi m, mul_le_mul_of_nonneg_left (p_eta2 f) m,
    mul_le_mul_of_nonneg_left (eta_le f) n,
    show 6*eta f ≤ (repeats f : ℝ) * 2 by linarith [eta_le f,N_one f],
    mul_nonneg m (sq_nonneg (eta f))]

end SquarePacking.WastedSpace.FourAngles
