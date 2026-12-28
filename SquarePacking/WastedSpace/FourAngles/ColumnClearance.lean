module

public import SquarePacking.WastedSpace.FourAngles.RowClearance
public import SquarePacking.WastedSpace.FourAngles.ColumnBounds
import Mathlib.Tactic.Linarith

/-! # Width at the foot of every occupied column -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

namespace Scheduled

variable {l} {W δ : ℝ} (h : l.Scheduled W δ)
include h

/-- Passing from slot j to the last slot costs one unit per slot. The
change in the sloping boundary is at most 2t per slot. -/
theorem last_slot {j : ℕ} (hj : j < f.m) :
    (j : ℝ) + 1 - (1 + (1 - l.v) * f.p) * (f.t * j) ≤
      (f.m : ℝ) - 1 + l.v * f.p + 2 * f.t := by
  have a : (j : ℝ) + 1 ≤ f.m := by exact_mod_cast hj
  have b : 1 + (1 - l.v) * f.p ≤ 2 := by
    linarith only [f.psmall,mul_nonneg l.v_bounds.1 f.pnn]
  have c := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (h.scale hj.le).2)
  have d := mul_le_mul_of_nonneg_right (show 2 * f.t ≤ 1 by linarith [f.small])
    (sub_nonneg.mpr a)
  linarith only [c,d,h.exact_size,f.pnn]

theorem sides {j : ℕ} (hj : j < f.m) (active : l.first j < l.b) : l.columnWidth j ≤ W := by
  have a := h.last_slot hj
  have b := (h.balance active.le (l.aligned_column j)).1
  have c := h.width.1
  unfold target at c
  have d : f.t * l.first j ≤ f.t * l.base j := by
    unfold base
    apply mul_le_mul_of_nonneg_left _ f.ht.le
    linarith only [mul_le_mul_of_nonneg_left l.pitch_lower
      (Nat.cast_nonneg (α := ℝ) (l.first j)), f.ht]
  unfold ratio direction at b
  unfold v at a c
  unfold columnWidth
  cases s : l.left
  · simp only [s,side,Bool.false_eq_true,↓reduceIte] at a b c ⊢
    have scale : f.t * (j + (1 : ℝ)) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left
        (show (j : ℝ) + 1 ≤ f.m by exact_mod_cast hj) f.ht.le).trans_eq h.exact_size
    linarith only [a,b,c,d,h.margin.1,f.ht,
      mul_le_mul_of_nonneg_left f.Dhi (show 0 ≤ (j : ℝ) + 1 by positivity),
      mul_le_mul_of_nonneg_left scale f.ht.le]
  · simp only [s,side,↓reduceIte] at a b c ⊢
    obtain ⟨lo,hi⟩ := h.scale hj.le
    have g : f.p - 2 * f.t ≤ l.σ := by rw [l.σ_eq]; exact (slopes l.v_bounds).2.1
    linarith only [a,b,c,d,h.margin.1,f.ht, mul_nonneg f.ht.le l.σp.le,
      mul_le_mul_of_nonneg_right g lo, mul_le_mul_of_nonneg_left hi f.ht.le]

end Scheduled

end Layer

end SquarePacking.WastedSpace.FourAngles
