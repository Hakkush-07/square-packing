module

public import SquarePacking.WastedSpace.FourAngles.RowClearance
import Mathlib.Tactic.Linarith

/-! # The upper cut above all tilted rows -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

theorem row_ends {i : ℕ} (hn : l.omitted i < f.m) :
    (l.offset i : ℝ) ≤ l.lastStart i + l.C ∧
    l.lastStart i + l.C ≤ l.offset i + ((f.m : ℝ) - l.omitted i) + 1 := by
  have a : (l.omitted i : ℝ) + 1 ≤ f.m := by exact_mod_cast hn
  have b : 0 ≤ (f.m : ℝ) - l.omitted i - 1 := by linarith
  unfold lastStart
  constructor
  · linarith only [mul_nonneg b l.step_pos.le, l.pp, l.cp]
  · linarith only [mul_le_of_le_one_right b l.step_le, l.ple, l.cle]

namespace Scheduled

variable {l} {W δ : ℝ} (h : l.Scheduled W δ)
include h

theorem rows {i : ℕ} (hi : i < l.b) (hn : l.omitted i < f.m) :
    l.rowTop l.outgoing i ≤ l.level δ := by
  have a : (i : ℝ) + 1 ≤ l.b := by exact_mod_cast hi
  have b := h.excess hi.le hn.le (l.aligned_row i)
  have c := l.gap
  have d := l.factor_mul
  obtain ⟨e,g⟩ := l.row_ends hn
  unfold rowTop level μ
  rcases side_cases l.left with side | side
  · unfold direction at b c
    rw [side] at b c ⊢
    have up : 0 ≤ l.σ - l.outgoing ∧ l.σ - l.outgoing ≤ 2 * f.t := by
      constructor <;> linarith only [c, f.ht,
        mul_nonneg f.ht.le d.1, mul_le_mul_of_nonneg_left
          (d.2.trans (show 3 * f.p ≤ 1 by linarith [f.psmall])) f.ht.le]
    rw [max_eq_right (mul_le_mul_of_nonneg_left e up.1)]
    rw [l.offset_eq,side] at g
    have w := mul_le_mul_of_nonneg_left g up.1
    have eq := congrArg (fun z => z * ((f.m : ℝ) - l.omitted i)) c
    have adj := congrArg (fun z => z * (1 + factor l.left l.u * f.p)) h.exact_size
    linarith only [a,b,w,eq,adj,up.2,l.pitch_coarse,h.margin.1,f.ht,
      mul_nonneg f.pnn (mul_nonneg f.ht.le (Nat.cast_nonneg (α := ℝ) i))]
  · unfold direction at b c
    rw [side] at b c ⊢
    have down : l.σ - l.outgoing ≤ 0 := by
      linarith only [c, mul_le_mul_of_nonneg_left
        (d.2.trans (show 3 * f.p ≤ 1 by linarith [f.psmall])) f.ht.le]
    rw [max_eq_left (mul_le_mul_of_nonpos_left e down), l.offset_eq, side]
    linarith only [a,b,l.pitch_coarse,h.margin.1,f.ht,f.pnn,
      congrArg (fun z => z * (l.omitted i : ℝ)) c]

end Scheduled

end Layer

end SquarePacking.WastedSpace.FourAngles
