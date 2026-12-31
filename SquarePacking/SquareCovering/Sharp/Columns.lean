module

public import SquarePacking.SquareCovering.Sharp.Reset
public import SquarePacking.SquareCovering.Profile.Narrow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Covering the columns left by a reset -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Sharp

open Construction Profile

variable {a : Timing} {u : ℝ}

namespace Scale

variable (h : Scale a u)
include h

theorem one : 1 ≤ u := by linarith only [h.large]
theorem large_sq : 1000000 ≤ u ^ 2 := h.large.trans (le_self_pow₀ h.one (by decide))
theorem tilt_sq : a.t * (u ^ 2) ^ 2 = 1 := by linarith only [h.tilt]

/-- Cutting into intervals of length at most `u³` costs order `u²`
per interval, including the difference between the wall and its
enclosing rectangle. The large vertical side need not be integral. -/
theorem columns {b : ℕ} {T p : ℝ} (hb : 0 < b) (hp : 0 < p) (hi : p ≤ 2 * a.t)
    (size : a.t * b ≤ 1000) (room : 29 ≤ a.t ^ 2 * (T - p * b)) :
    Build univ (b * T - p * (b : ℝ) ^ 2 / 2 + 3000000 * u ^ 3) (retired b T p) := by
  have hu := h.up
  have ht := a.pos
  have du : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ h.one (by decide)
  have low : 500 * u ^ 2 ≤ T - p * b := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    linarith only [room, congrArg (a.t * ·) h.tilt_sq, a.small, mul_le_mul_of_nonneg_left
      (show u ^ 2 ≤ (u ^ 2) ^ 2 from le_self_pow₀ (one_le_pow₀ h.one) (by decide)) (sq_nonneg a.t)]
  have cover : Build univ ((T - p * b) * b + p * (b : ℝ) ^ 2 / 2 +
      1100 * (u ^ 2 + 2 * (a.t * u ^ 2) * u * b)) (Profile.wall (T - p * b) p b) := by
    refine join_pieces (by linarith only [h.large]) (by linarith only [h.tilt])
      (by norm_num) hp.le hb ?_
    intro w n hw _ hn lim
    have s : 500 * u ^ 2 ≤ w + p * n :=
      low.trans (hw.trans (le_add_of_nonneg_right (by positivity)))
    refine (rectangle h.large hn lim s).mono ?_ ?_
    · have x : p * (n : ℝ) ^ 2 ≤ 2 * u ^ 2 := by
        linarith only [mul_le_mul hi (pow_le_pow_left₀ (Nat.cast_nonneg n) lim 2)
          (sq_nonneg _) (by positivity), congrArg (· * u ^ 2) h.tilt]
      linarith only [x, sq_nonneg u]
    · rintro x y ⟨x0,x1,y0,y1⟩
      exact ⟨⟨x0, by linarith only [x1, mul_le_mul_of_nonneg_left y1 hp.le]⟩, y0, y1⟩
  refine ((swap cover).halfTurn b T).mono ?_ ?_
  · linarith only [du, mul_le_mul_of_nonneg_right size (pow_nonneg hu.le 3), sq_nonneg u]
  rintro x y ⟨x0,x1,y0,y1⟩
  exact ⟨sub_nonneg.mpr y1, by linarith only [y0], sub_nonneg.mpr x1, sub_le_self _ x0⟩

end Scale

end SquarePacking.SquareCovering.Sharp
