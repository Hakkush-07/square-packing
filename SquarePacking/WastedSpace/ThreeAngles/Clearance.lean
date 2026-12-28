module

public import SquarePacking.WastedSpace.ThreeAngles.Advance
public import SquarePacking.WastedSpace.ThreeAngles.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Width available to rows and to the final occupied slot -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase

namespace Layer

variable {F : Layout} (l : Layer F)

theorem pitch_lower : 1 ≤ l.pitch := l.width_lo.trans l.width_pitch

theorem pitch_upper : l.pitch ≤ 1 + F.pos.t + 7*F.pos.t^2 := by
  change F.pos.a + _ ≤ _
  linarith only [F.pos.ahi]

theorem pitch_coarse : l.pitch ≤ 1 + 2*F.pos.t := by
  linarith only [l.pitch_upper,FourAngles.Layer.t_sq F.pos,F.pos.ht]

theorem step_upper : l.step ≤ 1 - F.pos.t + l.v * F.pos.p * F.pos.t := by
  have e : l.step - l.C = l.step * l.P * l.C * l.shear := by
    have w := l.width_step
    unfold width σ at w
    linear_combination l.C * w - l.step * l.unit - l.step * l.P * l.sin_eq
  have c : l.step * l.P * l.C ≤ l.P := by
    linarith only [mul_le_of_le_one_left l.pp.le l.step_le,
      mul_le_of_le_one_right (mul_pos l.step_pos l.pp).le l.cle]
  have g := mul_le_mul_of_nonneg_right c l.shear_nn
  unfold C P shear at e g
  unfold Frame.c at e g
  linarith only [e,g]

theorem scale {n : ℕ} (hn : n ≤ F.pos.m) : F.pos.t * n ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg F.pos.ht.le (Nat.cast_nonneg _), ?_⟩
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) F.pos.ht.le).trans_eq F.scale.tm

open FourAngles (side side_cases)

theorem offset_eq (i : ℕ) : (l.offset i : ℝ) = side l.left * l.omitted i := by
  unfold offset side
  cases l.left <;> simp


theorem reserve_upper {i : ℕ} (hn : l.omitted i < F.pos.m) :
    l.reserve i ≤ (1 - side l.left) * l.omitted i + 2*F.neg.t := by
  have e := mul_le_mul_of_nonneg_right
    (show (l.omitted i : ℝ) ≤ F.pos.m by exact_mod_cast hn.le) (sq_nonneg F.neg.t)
  have g := mul_le_mul_of_nonneg_left F.neg.Dhi (Nat.cast_nonneg (α := ℝ) (l.omitted i))
  unfold reserve side
  cases l.left <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    linarith only [g,e,F.mtt,F.neg.ht]

theorem row_span {i : ℕ} (hn : l.omitted i < F.pos.m) :
    l.lastStart i + l.C + l.reserve i ≤ (F.pos.m : ℝ) + F.pos.p -
      (1 - F.pos.t * l.omitted i) + l.v * F.pos.p * (1 - F.pos.t * l.omitted i) +
        2 * F.neg.t := by
  have c : (l.omitted i : ℝ) < F.pos.m := by exact_mod_cast hn
  have b := mul_le_mul_of_nonneg_left l.step_upper (sub_nonneg.mpr c.le)
  unfold lastStart
  rw [l.offset_eq]
  linarith only [b,l.step_lo,l.reserve_upper hn,F.scale.tm,
    show l.P = F.pos.p from rfl,congrArg (fun z => l.v * F.pos.p * z) F.scale.tm]

theorem row_shear {i : ℕ} (hn : l.omitted i < F.pos.m) :
    3/2 * F.pos.p * (1 - (1 - side l.left) * (F.pos.t * l.omitted i)) - 6*F.neg.t ≤
      F.neg.t * l.σ * l.lastStart i := by
  have b : 1 - (1 - side l.left) * (F.pos.t * l.omitted i) ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨a,c⟩ := scale hn.le
    rcases side_cases l.left with e | e <;> rw [e] <;> constructor <;> linarith
  have a : (l.omitted i : ℝ) + 1 ≤ F.pos.m := by exact_mod_cast hn
  have start : (F.pos.m : ℝ) - (1 - side l.left) * l.omitted i - 2 ≤ l.lastStart i := by
    have q := mul_le_mul_of_nonneg_left l.step_lo
      (show 0 ≤ (F.pos.m : ℝ) - l.omitted i - 1 by linarith)
    unfold C Frame.c at q
    unfold lastStart
    rw [l.offset_eq]
    linarith only [l.pp,q,F.scale.tm,(scale hn.le).1,F.pos.ht]
  have high : l.σ ≤ 1 := by linarith [l.σle,F.pos.shi,F.pos.psmall]
  rw [F.ratio]
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left start F.pos.ht.le) l.σp.le,
    congrArg (fun z => z*l.σ) F.scale.tm,
    mul_le_mul_of_nonneg_right l.slope_bounds.1 b.1,mul_le_mul_of_nonneg_left b.2 F.neg.ht.le,
    mul_le_mul_of_nonneg_left high F.pos.ht.le,F.ratio,F.neg.ht]

namespace Scheduled

variable {l} {W : ℝ} (h : l.Scheduled W)
include h

theorem clearance : l.RowClearance W := by
  intro i _ hn
  have bal := (l.balance (l.aligned_row i)).1
  have width := h.width.1
  unfold target at width
  have sh := l.row_shear hn
  unfold ratio at bal
  unfold rightEdge
  cases e : l.left <;> simp only [side,e,Bool.false_eq_true,↓reduceIte] at sh bal <;>
    linarith only [l.row_span hn,sh,bal,width,F.neg.ht,mul_nonneg F.neg.ht.le l.pp.le,
      mul_le_mul_of_nonneg_left l.pitch_lower
        (mul_nonneg F.neg.ht.le (Nat.cast_nonneg (α := ℝ) i))]

theorem sides {j : ℕ} (hj : j < F.pos.m) (_active : l.first j < l.b) :
    l.columnWidth j ≤ W := by
  have le : (j : ℝ) + 1 ≤ F.pos.m := by exact_mod_cast hj
  have a : (j : ℝ) + 1 - (1 + (3/2 - l.v) * F.pos.p) * (F.pos.t * j) ≤
      (F.pos.m : ℝ) - 1 + (l.v-1/2)*F.pos.p + 2 * F.pos.t := by
    have b : 1 + (3/2-l.v)*F.pos.p ≤ 2 := by
      linarith only [F.pos.psmall,mul_nonneg l.v_bounds.1 F.pos.pnn]
    have c := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (scale hj.le).2)
    have d := mul_le_mul_of_nonneg_right (show 2*F.pos.t ≤ 1 by linarith [F.pos.small])
      (sub_nonneg.mpr le)
    linarith only [c,d,F.scale.tm,F.pos.pnn]
  have b := (l.balance (l.aligned_column j)).1
  have c := h.width.1
  unfold target at c
  have d : F.neg.t * l.first j ≤ F.neg.t * l.base j := by
    unfold base
    apply mul_le_mul_of_nonneg_left _ F.neg.ht.le
    linarith only [mul_le_mul_of_nonneg_left l.pitch_lower
      (Nat.cast_nonneg (α := ℝ) (l.first j)), F.neg.ht]
  unfold ratio at b
  unfold columnWidth
  cases s : l.left
  · simp only [s,Bool.false_eq_true,↓reduceIte] at b ⊢
    linarith only [a,b,c,d,F.q_le,F.neg.ht,F.mtt,
      mul_le_mul_of_nonneg_right le (sq_nonneg F.neg.t),
      mul_le_mul_of_nonneg_left F.neg.Dhi (show 0 ≤ (j : ℝ)+1 by positivity)]
  · simp only [s,↓reduceIte] at b ⊢
    obtain ⟨lo,hi⟩ := scale hj.le
    linarith only [a,b,c,d,F.q_le,F.neg.ht,mul_nonneg F.neg.ht.le l.σp.le,
      congrArg (fun z => z*l.σ*j) F.ratio,
      mul_le_mul_of_nonneg_right l.slope_bounds.1 lo, mul_le_mul_of_nonneg_left hi F.neg.ht.le]

end Scheduled
end Layer

end SquarePacking.WastedSpace.ThreeAngles
