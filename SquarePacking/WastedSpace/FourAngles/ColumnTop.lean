module

public import SquarePacking.WastedSpace.FourAngles.ColumnClearance
import Mathlib.Tactic.Linarith

/-! # The upper cut above the last tile of each stack -/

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

theorem corner_upper {j : ℕ} (hj : j < f.m) (active : l.first j < l.b) :
    l.cornerX W j ≤ (f.m : ℝ) - j + 10 := by
  have b := h.scaled active.le
  have pitch : l.pitch ≤ 3 / 2 := by linarith [l.pitch_coarse, f.small]
  have foot : f.t * l.base j ≤ 4 := by
    unfold base
    linarith only [mul_le_mul_of_nonneg_right b l.pitch_pos.le, pitch, t_sq f, f.small]
  have a : (j : ℝ) < f.m := by exact_mod_cast hj
  have c : f.t * ((f.m : ℝ) - j + 10) ≤ 2 := by
    linarith only [h.exact_size, f.small, (h.scale hj.le).1]
  have s : l.σ ≤ 1 := by linarith [l.σle, f.shi, f.psmall]
  have d := mul_le_of_le_one_right (mul_nonneg f.ht.le
    (show 0 ≤ (f.m : ℝ) - j + 10 by linarith)) s
  unfold cornerX
  apply (div_le_iff₀ l.det_pos).mpr
  linarith only [h.wide.2,c,d,foot,
    mul_le_mul_of_nonneg_left f.Dlo (Nat.cast_nonneg (α := ℝ) j)]

/-- The correction from projecting a sloping stack onto the outgoing
cut cancels the extra p in the height of the right columns. -/
theorem stack_height {i : ℕ} (hi : i ≤ l.b) :
    (l.b - (i : ℝ)) * f.C * (1 - f.t * l.outgoing) ≤
      (l.b - (i : ℝ)) - f.p + f.p * (f.t * i) + 8 * f.t := by
  have a : 0 ≤ (l.b : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hi)
  obtain ⟨s,c⟩ := slopes (f := f) l.next_bounds
  have t : l.outgoing ≤ 1 := by
    unfold outgoing
    linarith [s.2,f.shi,f.psmall]
  have det : 0 ≤ 1 - f.t * l.outgoing := by
    linarith only [mul_le_of_le_one_right f.ht.le t, f.small]
  have d := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right a f.Cle) det
  have z : f.p - 2 * f.t ≤ l.outgoing := c.1
  have g := mul_le_mul_of_nonneg_right z (mul_nonneg f.ht.le a)
  have len : f.t * (l.b - (i : ℝ)) ≤ 2 := by
    linarith only [h.scaled (le_refl l.b), mul_nonneg f.ht.le (Nat.cast_nonneg (α := ℝ) i)]
  linarith only [d,g, mul_le_mul_of_nonneg_left len f.ht.le,
    mul_le_mul_of_nonneg_left h.close.1 f.pnn, p_sq f]

theorem tops {j : ℕ} (hj : j < f.m) (active : l.first j < l.b) :
    l.columnTop W l.outgoing j ≤ l.level δ := by
  have a := h.excess active.le hj.le (l.aligned_column j)
  have g := l.gap
  have top : l.outgoing ≤ f.p + f.t := (slopes l.next_bounds).2.2
  have b := l.factor_mul
  unfold columnTop level μ
  cases s : l.left
  · have d : 0 ≤ l.σ - l.outgoing ∧ l.σ - l.outgoing ≤ 2 * f.t := by
      simp only [s,direction,side,Bool.false_eq_true,↓reduceIte] at g
      rw [s] at b
      constructor <;> linarith only [g,f.ht,mul_nonneg f.ht.le b.1,
        mul_le_mul_of_nonneg_left (b.2.trans
          (show 3 * f.p ≤ 1 by linarith [f.psmall])) f.ht.le]
    have edge := mul_le_mul_of_nonneg_left (h.corner_upper hj active) d.1
    have pos : 0 ≤ f.t + l.outgoing :=
      add_nonneg f.ht.le (slopes (f := f) l.next_bounds).1.1
    have eq := congrArg (fun z => z * (1 + factor false l.u * f.p)) h.exact_size
    simp only [s,direction,side,Bool.false_eq_true,↓reduceIte] at a g ⊢
    unfold base
    linarith only [a, edge, d.2, h.stack_height active.le, top, eq, h.margin.1, f.ht,
      congrArg (fun z => z * ((f.m : ℝ) - j)) g, mul_le_of_le_one_right pos f.Cle]
  · have high : l.σ ≤ f.p + f.t := by rw [l.σ_eq]; exact (slopes l.v_bounds).2.2
    simp only [s,direction,side,↓reduceIte] at a g ⊢
    unfold base
    linarith only [a,high,h.margin.1,f.ht,congrArg (fun z => z * (j : ℝ)) g]

end Scheduled

end Layer

end SquarePacking.WastedSpace.FourAngles
