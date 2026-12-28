module

public import SquarePacking.WastedSpace.ThreeAngles.Clearance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matching the output cut above every row and stack -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase

namespace Layer

variable {F : Layout} (l : Layer F)

theorem row_ends {i : ℕ} (hn : l.omitted i < F.pos.m) :
    (l.offset i : ℝ) ≤ l.lastStart i + l.C ∧
    l.lastStart i + l.C ≤ l.offset i + ((F.pos.m : ℝ) - l.omitted i) + 1 := by
  have a : (l.omitted i : ℝ) + 1 ≤ F.pos.m := by exact_mod_cast hn
  have b : 0 ≤ (F.pos.m : ℝ) - l.omitted i - 1 := by linarith
  unfold lastStart
  constructor
  · linarith only [mul_nonneg b l.step_pos.le, l.pp, l.cp]
  · linarith only [mul_le_of_le_one_right b l.step_le, l.ple, l.cle]


theorem gap_bounds : |l.σ - l.outgoing| ≤ F.pos.t := by
  rw [l.gap,abs_mul,abs_of_pos F.pos.ht]
  exact mul_le_of_le_one_right F.pos.ht.le (change_bounds _ _)

namespace Scheduled

variable {l} {W : ℝ} (h : l.Scheduled W)
include h

theorem scaled {i : ℕ} (hi : i ≤ l.b) : F.neg.t * i ≤ 2 := by
  have e : (i : ℝ) ≤ l.b := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_left e F.neg.ht.le, h.close.2, F.pos.psmall]

/-- The inclination of the stack gives back p times its scaled height.
Using a constant drift leaves the extra term proportional to u nonpositive. -/
theorem excess {i n : ℕ} (hi : i ≤ l.b) (hn : n ≤ F.pos.m) (a : l.Aligned i n) :
    (i : ℝ) * (l.pitch - 1) + (if l.left then 0 else F.pos.p) * (F.neg.t*i) ≤
      (if l.left then 2/3 - 4/9*F.pos.p else 2/3 + 2*F.pos.p) * (F.pos.t*n) +
        40 * F.neg.t := by
  have b : (i : ℝ) * (l.pitch - 1) ≤ 2/3*(F.neg.t*i) + 14*F.pos.t := by
    have q : F.pos.t * i ≤ 2 := (mul_le_mul_of_nonneg_right F.q_le
      (Nat.cast_nonneg (α := ℝ) i)).trans (h.scaled hi)
    rw [F.ratio]
    linarith only [mul_le_mul_of_nonneg_left l.pitch_upper (Nat.cast_nonneg (α := ℝ) i),
      mul_le_mul_of_nonneg_left q F.pos.ht.le]
  have g := (l.balance a).2
  obtain ⟨np,nu⟩ := scale hn
  have e := mul_nonneg (mul_nonneg l.lo F.pos.pnn) np
  unfold ratio v at g
  cases s : l.left <;> simp only [s,Bool.false_eq_true,↓reduceIte] at g ⊢
  · linarith only [b,g,e,mul_le_mul_of_nonneg_left g F.pos.pnn,
      mul_nonneg e F.pos.pnn,mul_le_mul_of_nonneg_right F.p2 np,
      mul_le_mul_of_nonneg_left nu F.neg.ht.le,F.q_le,F.neg.ht,
      mul_le_mul_of_nonneg_right F.pos.psmall F.pos.ht.le]
  · linarith only [b,g,e,F.q_le,F.neg.ht]

theorem rows {i : ℕ} (hi : i < l.b) (hn : l.omitted i < F.pos.m) :
    l.rowTop l.outgoing i ≤ l.level := by
  have a : (i : ℝ)+1 ≤ l.b := by exact_mod_cast hi
  have b := h.excess hi.le hn.le (l.aligned_row i)
  have c := l.gap
  obtain ⟨e,g⟩ := l.row_ends hn
  have d := (abs_le.mp l.gap_bounds).2
  unfold rowTop level
  cases s : l.left
  · simp only [s,change,Bool.false_eq_true,↓reduceIte] at b c ⊢
    have up : 0 ≤ l.σ - l.outgoing := by
      linarith only [c,F.pos.ht,mul_nonneg F.pos.ht.le F.pos.pnn]
    rw [max_eq_right (mul_le_mul_of_nonneg_left e up)]
    rw [offset,s,ite_eq_right (by decide),Nat.cast_zero] at g
    linarith only [a,b,mul_le_mul_of_nonneg_left g up,d,l.pitch_coarse,F.q_le,F.neg.ht,
      congrArg (fun z => z*((F.pos.m : ℝ)-l.omitted i)) c,
      congrArg (fun z => z*(2/3+2*F.pos.p)) F.scale.tm,
      mul_nonneg F.pos.pnn (mul_nonneg F.neg.ht.le (Nat.cast_nonneg (α := ℝ) i))]
  · simp only [s,change,↓reduceIte] at b c ⊢
    have down : l.σ - l.outgoing ≤ 0 := by
      linarith only [c,F.pos.ht,mul_le_mul_of_nonneg_left F.pos.psmall F.pos.ht.le]
    rw [max_eq_left (mul_le_mul_of_nonpos_left e down),offset,s,ite_eq_left rfl]
    linarith only [a,b,l.pitch_coarse,F.q_le,F.neg.ht,F.pos.pnn,
      congrArg (fun z => z*(l.omitted i : ℝ)) c]

theorem corner_upper {j : ℕ} (hj : j < F.pos.m) (active : l.first j < l.b) :
    l.cornerX W j ≤ (F.pos.m : ℝ) - j + 10 := by
  have b := h.scaled active.le
  have pitch : l.pitch ≤ 3 / 2 := by linarith [l.pitch_coarse, F.q_le, F.neg.small]
  have foot : F.neg.t * l.base j ≤ 4 := by
    unfold base
    linarith only [mul_le_mul_of_nonneg_right b l.pitch_pos.le, pitch,
      FourAngles.Layer.t_sq F.neg, F.neg.small]
  have a : (j : ℝ) < F.pos.m := by exact_mod_cast hj
  have c : F.neg.t * ((F.pos.m : ℝ) - j + 10) ≤ 2 := by
    linarith only [F.tm, F.neg.small, mul_nonneg F.neg.ht.le (Nat.cast_nonneg (α := ℝ) j)]
  have s : l.σ ≤ 1 := by linarith [l.σle, F.pos.shi, F.pos.psmall]
  have d := mul_le_of_le_one_right (mul_nonneg F.neg.ht.le
    (show 0 ≤ (F.pos.m : ℝ) - j + 10 by linarith)) s
  unfold cornerX
  apply (div_le_iff₀ l.det_pos).mpr
  linarith only [h.wide.2,c,d,foot,
    mul_le_mul_of_nonneg_left F.neg.Dlo (Nat.cast_nonneg (α := ℝ) j)]

/-- The correction from projecting a sloping stack onto the outgoing
cut cancels the extra p in the height of the right columns. -/
theorem stack_height {i : ℕ} (hi : i ≤ l.b) :
    (l.b - (i : ℝ)) * F.neg.C * (1 - F.neg.t * l.outgoing) ≤
      (l.b - (i : ℝ)) - F.pos.p + F.pos.p * (F.neg.t * i) + 8 * F.neg.t := by
  have a : 0 ≤ (l.b : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hi)
  obtain ⟨s,c⟩ := l.slopes
  have t : l.outgoing ≤ 1 := by
    linarith [s.2,F.pos.shi,F.pos.psmall]
  have det : 0 ≤ 1 - F.neg.t * l.outgoing := by
    linarith only [mul_le_of_le_one_right F.neg.ht.le t, F.neg.small]
  have d := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right a F.neg.Cle) det
  have z : F.pos.p - 2 * F.neg.t ≤ l.outgoing := c.1
  have g := mul_le_mul_of_nonneg_right z (mul_nonneg F.neg.ht.le a)
  have len : F.neg.t * (l.b - (i : ℝ)) ≤ 2 := by
    linarith only [h.scaled (le_refl l.b), mul_nonneg F.neg.ht.le (Nat.cast_nonneg (α := ℝ) i)]
  linarith only [d,g, mul_le_mul_of_nonneg_left len F.neg.ht.le,
    mul_le_mul_of_nonneg_left h.close.1 F.pos.pnn, F.p2]


theorem tops {j : ℕ} (hj : j < F.pos.m) (active : l.first j < l.b) :
    l.columnTop W l.outgoing j ≤ l.level := by
  have a := h.excess active.le hj.le (l.aligned_column j)
  have g := l.gap
  unfold columnTop level
  cases s : l.left
  · simp only [s,change,Bool.false_eq_true,↓reduceIte] at a g ⊢
    have d : 0 ≤ l.σ - l.outgoing := by
      linarith only [g,F.pos.ht,mul_nonneg F.pos.ht.le F.pos.pnn]
    have edge := mul_le_mul_of_nonneg_left (h.corner_upper hj active) d
    have pos := add_nonneg F.neg.ht.le l.slopes.1.1
    unfold base
    linarith only [a,edge,(abs_le.mp l.gap_bounds).2,h.stack_height active.le,
      l.slopes.2.2,F.neg.ht,F.q_le,congrArg (fun z => z*(2/3+2*F.pos.p)) F.scale.tm,
      congrArg (fun z => z*((F.pos.m : ℝ)-j)) g,mul_le_of_le_one_right pos F.neg.Cle]
  · simp only [s,change,↓reduceIte] at a g ⊢
    unfold base
    linarith only [a,l.slope_bounds.2,F.neg.ht,congrArg (fun z => z*(j : ℝ)) g]

theorem bounds : l.Bounds W l.outgoing l.level :=
  ⟨l.slopes.1,h.clearance,fun _ => h.rows,fun _ => h.sides,fun _ => h.tops⟩

end Scheduled
end Layer

end SquarePacking.WastedSpace.ThreeAngles
