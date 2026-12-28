module

public import SquarePacking.WastedSpace.FourAngles.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Explicit pitch and step estimates for the two tilts -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

theorem p_sq (f : Frame) : f.p ^ 2 ≤ 2 * f.t := by
  linarith only [f.psq, sq_nonneg f.t]

theorem t_sq (f : Frame) : f.t ^ 2 ≤ f.t / 100 := by
  have a := mul_le_mul_of_nonneg_left f.small f.ht.le
  linarith [f.ht]

theorem delta_sin :
    f.p - l.P = side l.left * l.C * f.t - (l.C - f.c) * f.s := by
  rw [← l.sin_eq]
  unfold slope side
  cases l.left <;> simp only [Bool.false_eq_true, ↓reduceIte, Frame.σ] <;>
    linarith only [f.cs]

theorem sin_bounds : 0 ≤ f.p - l.P ∧ f.p - l.P ≤ f.t := by
  have d := mul_nonneg (sub_nonneg.mpr l.clo) f.sp.le
  have a := l.delta_sin
  cases h : l.left
  · have c : l.C = f.c := by simp [C, angle, h, f.cos_eq, Frame.c]
    rw [c] at a
    simp only [side,h,Bool.false_eq_true,ite_false] at a
    constructor <;> linarith [f.ht]
  · have b : l.C - f.c ≤ f.t := by unfold Frame.c; linarith [l.cle]
    have q := mul_le_mul_of_nonneg_right b f.sp.le
    have r := mul_le_mul_of_nonneg_right l.clo f.ht.le
    unfold Frame.c at r
    simp only [side,h,↓reduceIte] at a
    constructor <;> linarith only [a,d,q,r,
      mul_le_mul_of_nonneg_right l.cle f.ht.le,
      mul_le_mul_of_nonneg_right (show f.s ≤ 1/2 by linarith [f.shi,f.psmall]) f.ht.le,
      t_sq f, f.ht]

/-- Subtract the two unit circle equations to control the change of cosine. -/
theorem cos_bounds :
    l.C - f.c ∈ Icc (side l.left * f.p * f.t - 5 * f.t ^ 2)
      (side l.left * f.p * f.t + f.t ^ 2) := by
  have gap : l.C - f.c ≤ f.t := by unfold Frame.c; linarith [l.cle]
  have a := l.delta_sin
  have b := mul_nonneg (sub_nonneg.mpr l.clo) f.sp.le
  have c := mul_le_mul_of_nonneg_right gap f.sp.le
  have d := mul_le_mul_of_nonneg_right l.clo f.ht.le
  unfold Frame.c at d
  have proj : f.p - l.P ∈ Icc (side l.left * f.t - f.t ^ 2 - f.t * f.s)
      (side l.left * f.t) := by
    rcases side_cases l.left with e | e <;> rw [e] at a ⊢ <;> constructor <;>
      linarith only [a,b,c,d, mul_le_mul_of_nonneg_right l.cle f.ht.le, sq_nonneg f.t]
  have m := mul_le_mul_of_nonneg_left proj.1 f.pnn
  have n := mul_le_mul_of_nonneg_left proj.2 f.pnn
  have sp : f.p * f.s ≤ 3 * f.t := by
    linarith only [mul_le_mul_of_nonneg_left f.shi f.pnn, p_sq f, f.ht]
  have coslo : 2 - 2 * f.t ≤ l.C + f.c := by
    have cc := l.clo
    unfold Frame.c at cc ⊢
    linarith
  have coshi := add_le_add l.cle f.cle
  have nn := sub_nonneg.mpr l.clo
  constructor
  · linarith only [m, l.unit, f.unit, mul_le_mul_of_nonneg_left coshi nn,
      mul_le_mul_of_nonneg_left sp f.ht.le,
      mul_le_mul_of_nonneg_right (show f.p ≤ 1 by linarith [f.psmall]) (sq_nonneg f.t),
      pow_le_pow_left₀ l.sin_bounds.1 l.sin_bounds.2 2, sq_nonneg f.t]
  · linarith only [n, l.unit, f.unit, mul_le_mul_of_nonneg_left coslo nn,
      mul_le_mul_of_nonneg_left gap f.ht.le, sq_nonneg (f.p - l.P)]

theorem step_upper : l.step ≤ 1 - f.t + l.v * f.p * f.t + f.t ^ 2 := by
  have s : l.step - l.C = l.step * l.P * l.C * l.shear := by
    have w := l.width_step
    unfold width σ at w
    linear_combination l.C * w - l.step * l.unit - l.step * l.P * l.sin_eq
  have a := mul_le_of_le_one_left l.pp.le l.step_le
  have b := mul_le_of_le_one_right (mul_pos l.step_pos l.pp).le l.cle
  have c : l.step * l.P * l.C ≤ f.p := by linarith only [a,b,l.sin_bounds.1]
  have h := mul_le_mul_of_nonneg_right c l.shear_nn
  unfold shear at s h
  have g := l.cos_bounds.2
  unfold Frame.c at g
  unfold v
  linarith only [s,h,g]

theorem pitch_lower : 1 ≤ l.pitch := l.width_lo.trans l.width_pitch

theorem pitch_upper : l.pitch ≤ 1 + f.t - side l.left * f.p * f.t + 12 * f.t ^ 2 := by
  have lo := l.clo
  unfold Frame.c at lo
  have a : 1 / l.C ≤ 1 + (1 - l.C) + 2 * f.t ^ 2 := by
    rw [div_le_iff₀ l.cp]
    have b : 1 - l.C ≤ f.t := by linarith only [lo]
    have c : 1 / 2 ≤ l.C := by linarith [f.small]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr l.cle) b 2,
      mul_le_mul_of_nonneg_left c (sq_nonneg f.t)]
  have g := l.cos_bounds.1
  unfold Frame.c at g
  unfold pitch
  linarith only [a,g]

theorem pitch_coarse : l.pitch ≤ 1 + 2 * f.t := by
  have g := l.pitch_upper
  rcases side_cases l.left with e | e <;> rw [e] at g <;>
    linarith only [g, mul_nonneg f.pnn f.ht.le, t_sq f, f.ht]

end Layer

end SquarePacking.WastedSpace.FourAngles
