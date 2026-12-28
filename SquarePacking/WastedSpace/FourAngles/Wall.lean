module

public import SquarePacking.WastedSpace.FourAngles.FinalStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The wall estimate at every height on a closed width interval -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame} {W H : ℝ}

theorem start_bounds (h : Scale f) (w : W ∈ Icc (startWidth f) (startWidth f + 1)) :
    (f.m : ℝ) - 1 ≤ W ∧ W ≤ f.m + (1 : ℝ) := by
  have g := h.start.2
  unfold resetWidth at g
  exact ⟨h.start.1.trans w.1,by linarith [h.xs,w.2,f.ht]⟩

theorem short_wall (h : Scale f) (w : W ∈ Icc (startWidth f) (startWidth f + 1))
    (p : 0 ≤ H) (height : H ≤ 2 * f.m) :
    Fits (angles f : Set ℝ) (f.trapezoid W H) (f.area W H - (rate f * H + 50 * f.m)) := by
  obtain ⟨lo,hi⟩ := start_bounds h w
  apply (Fits.columns (A := (angles f : Set ℝ)) (by simp [angles]) (f.m-2) p).mono
  · rintro z ⟨a,b,c,d⟩
    rw [msub] at b
    exact ⟨a,by unfold Frame.X; linarith [mul_pos f.ht c],c,d⟩
  rw [msub,Frame.area]
  have t : f.t*H ≤ 2 := by linarith only [mul_le_mul_of_nonneg_left height f.ht.le,h.tm]
  linarith only [height,f.mlarge,mul_le_mul_of_nonneg_right hi p,
    mul_le_mul_of_nonneg_right t p,mul_nonneg (rate_pos f).le p]

theorem wall (h : Scale f) (w : W ∈ Icc (startWidth f) (startWidth f + 1)) (p : 0 ≤ H) :
    Fits (angles f : Set ℝ) (f.trapezoid W H) (f.area W H - (rate f * H + 50 * f.m)) := by
  rcases le_total H (2*f.m : ℝ) with short | tall
  · exact short_wall h w p short
  let d := (startWidth f - W + 1) / f.t
  have dp : 0 ≤ d := div_nonneg (by linarith [w.2]) f.ht.le
  have shift : f.t*d = startWidth f - W + 1 := mul_div_cancel₀ _ f.ht.ne'
  have td : f.t*d ≤ 1 := by linarith [w.1]
  have dm : d ≤ f.m := le_of_mul_le_mul_left (td.trans_eq h.tm.symm) f.ht
  obtain ⟨lo,hi⟩ := start_bounds h w
  let T := f.trapezoid W H
  let U := {z : Point | z ∈ T ∧ 1 < z.1 ∧ z.2 < d + f.s*(z.1-1)}
  let V := {z : Point | z ∈ T ∧ 1 < z.1 ∧ d + f.s*(z.1-1) < z.2}
  have cols := stack_sum f U 1 (d-1) f.s (f.m-2)
  have bottom : Fits (angles f : Set ℝ) U
      (((f.m : ℝ)-2)*(d-1)+f.s*((f.m : ℝ)-2)*((f.m : ℝ)-2-1)/2) := by
    rw [← msub]
    apply cols
    intro i i'
    have g : (i : ℝ)+1 ≤ f.m-2 := by rw [← msub]; exact_mod_cast i'
    apply rounded_stack f _ 0
    intro z x X y Y
    have left : 1 < z.1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have s := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) i)
      (show f.s ≤ 1 by linarith [f.shi,f.psmall])
    refine ⟨⟨by linarith,?_,y,by linarith⟩,left,?_⟩
    · unfold Frame.X
      linarith [mul_pos f.ht y]
    · linarith only [Y,mul_lt_mul_of_pos_left x f.sp]
  have base := repeated_wall h (W := startWidth f)
    ⟨le_rfl,by linarith [f.ht]⟩ (show 0 ≤ H-d by linarith)
  have top : Fits (angles f : Set ℝ) V
      (budget f.m f.t f.s (startWidth f) (H-d) 0 - (rate f*(H-d)+31*f.m)) := by
    unfold Fills at base
    apply base.move 1 d
    rintro z ⟨a,b,c,e⟩
    simp only [mul_zero,sub_zero] at c
    have y := (mul_pos f.sp a).trans c
    simp only [V,T,mem_ofPred_eq,Frame.trapezoid,Frame.X]
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> linarith
  have first : Fits (angles f : Set ℝ) {z : Point | z ∈ T ∧ z.1 < 1} (H-1) := by
    have a : Fits (angles f : Set ℝ) (box 1 H) (H-1) := by
      simpa using Fits.columns (A := (angles f : Set ℝ)) (by simp [angles]) 1 p
    apply a.mono _ le_rfl
    rintro z ⟨a,b,c,e⟩
    exact ⟨⟨a,by unfold Frame.X; linarith [f.mlarge,mul_pos f.ht c],c,e⟩,b⟩
  have joined := bottom.add (T := {z : Point | z ∈ T ∧ 1 < z.1}) top
    (fun _ a => ⟨a.1,a.2.1⟩) (fun _ a => ⟨a.1,a.2.1⟩)
    (fun _ a b => a.2.2.not_ge b.2.2.le)
  apply (first.add (T := T) joined (fun _ a => a.1) (fun _ a => a.1)
    (fun _ a b => a.2.not_ge b.2.le)).lower
  unfold Frame.area budget
  have s := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) f.m)
    (show f.s ≤ 1 by linarith [f.shi,f.psmall])
  linarith only [s,dm,f.sp,f.mlarge, mul_nonneg (rate_pos f).le dp,
    mul_le_mul_of_nonneg_right hi dp,mul_le_mul_of_nonneg_right td dp,
    congrArg (fun x => x*(H-d)) shift]

end SquarePacking.WastedSpace.FourAngles
