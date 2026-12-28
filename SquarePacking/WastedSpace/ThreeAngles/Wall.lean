module

public import SquarePacking.WastedSpace.ThreeAngles.Finish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A three-orientation wall at every height -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (budget)

open FourAngles (msub)

variable {F : Layout} {W H : ℝ}

theorem start_bounds (w : W ∈ Icc (target F 0) (target F 0 + 1)) :
    (F.pos.m : ℝ) - 2 ≤ W ∧ W ≤ F.pos.m + (1 : ℝ) := by
  obtain ⟨lo,hi⟩ := w
  unfold target at lo hi
  constructor <;> linarith only [lo,hi,F.pos.psmall,F.pos.pp,F.neg.ht,F.small]

theorem short_wall (w : W ∈ Icc (target F 0) (target F 0 + 1))
    (p : 0 ≤ H) (height : H ≤ 2 * F.pos.m) :
    Fits (angles F : Set ℝ) (F.neg.trapezoid W H)
      (F.neg.area W H - (rate F * H + 50 * F.pos.m)) := by
  obtain ⟨lo,hi⟩ := start_bounds w
  apply (Fits.columns (A := (angles F : Set ℝ)) (by simp [angles]) (F.pos.m-2) p).mono
  · rintro z ⟨a,b,c,d⟩
    rw [msub] at b
    exact ⟨a,by unfold Frame.X; linarith [mul_pos F.neg.ht c],c,d⟩
  rw [msub,Frame.area]
  have t : F.neg.t*H ≤ 3 := by linarith only [mul_le_mul_of_nonneg_left height F.neg.ht.le,F.tm]
  linarith only [height,F.pos.mlarge,mul_le_mul_of_nonneg_right hi p,
    mul_le_mul_of_nonneg_right t p,mul_nonneg (rate_pos F).le p]

theorem wall (w : W ∈ Icc (target F 0) (target F 0 + 1)) (p : 0 ≤ H) :
    Fits (angles F : Set ℝ) (F.neg.trapezoid W H)
      (F.neg.area W H - (rate F * H + 50 * F.pos.m)) := by
  rcases le_total H (2*F.pos.m : ℝ) with short | tall
  · exact short_wall w p short
  let d := (target F 0 - W + 1) / F.neg.t
  have dp : 0 ≤ d := div_nonneg (by linarith [w.2]) F.neg.ht.le
  have shift : F.neg.t*d = target F 0 - W + 1 := mul_div_cancel₀ _ F.neg.ht.ne'
  have td : F.neg.t*d ≤ 1 := by linarith [w.1]
  have dm : d ≤ F.pos.m := le_of_mul_le_mul_left (by linarith only [td,F.tm]) F.neg.ht
  obtain ⟨lo,hi⟩ := start_bounds w
  let T := F.neg.trapezoid W H
  let U := {z : Point | z ∈ T ∧ 1 < z.1 ∧ z.2 < d + F.pos.s*(z.1-1)}
  let V := {z : Point | z ∈ T ∧ 1 < z.1 ∧ d + F.pos.s*(z.1-1) < z.2}
  have cols := FourAngles.stack_sum_for (upright F) U 1 (d-1) F.pos.s (F.pos.m-3)
  have minus : ((F.pos.m - 3 : ℕ) : ℝ) = F.pos.m - 3 := by
    have q : 3 ≤ F.pos.m := by exact_mod_cast (show (3 : ℝ) ≤ F.pos.m by linarith [F.pos.mlarge])
    rw [Nat.cast_sub q]
    norm_num
  have bottom : Fits (angles F : Set ℝ) U
      (((F.pos.m : ℝ)-3)*(d-1)+F.pos.s*((F.pos.m : ℝ)-3)*((F.pos.m : ℝ)-3-1)/2) := by
    rw [← minus]
    apply cols
    intro i i'
    have g : (i : ℝ)+1 ≤ F.pos.m-3 := by rw [← minus]; exact_mod_cast i'
    apply FourAngles.rounded_stack_for (upright F) _ 0
    intro z x X y Y
    have left : 1 < z.1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have s := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) i)
      (show F.pos.s ≤ 1 by linarith [F.pos.shi,F.pos.psmall])
    refine ⟨⟨by linarith,?_,y,by linarith⟩,left,?_⟩
    · unfold Frame.X
      linarith [mul_pos F.neg.ht y]
    · linarith only [Y,mul_lt_mul_of_pos_left x F.pos.sp]
  have base := repeated_wall (F := F) (W := target F 0)
    ⟨le_rfl,by linarith [F.neg.ht]⟩ (show 0 ≤ H-d by linarith)
  have top : Fits (angles F : Set ℝ) V
      (budget F.pos.m F.neg.t F.pos.s (target F 0) (H-d) 0 - (rate F*(H-d)+30*F.pos.m)) := by
    unfold Fills at base
    apply base.move 1 d
    rintro z ⟨a,b,c,e⟩
    simp only [mul_zero,sub_zero] at c
    have y := (mul_pos F.pos.sp a).trans c
    simp only [V,T,mem_ofPred_eq,Frame.trapezoid,Frame.X]
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> linarith
  have first : Fits (angles F : Set ℝ) {z : Point | z ∈ T ∧ z.1 < 1} (H-1) := by
    have a : Fits (angles F : Set ℝ) (box 1 H) (H-1) := by
      simpa using Fits.columns (A := (angles F : Set ℝ)) (by simp [angles]) 1 p
    apply a.mono _ le_rfl
    rintro z ⟨a,b,c,e⟩
    exact ⟨⟨a,by unfold Frame.X; linarith [F.pos.mlarge,mul_pos F.neg.ht c],c,e⟩,b⟩
  have joined := bottom.add (T := {z : Point | z ∈ T ∧ 1 < z.1}) top
    (fun _ a => ⟨a.1,a.2.1⟩) (fun _ a => ⟨a.1,a.2.1⟩)
    (fun _ a b => a.2.2.not_ge b.2.2.le)
  apply (first.add (T := T) joined (fun _ a => a.1) (fun _ a => a.1)
    (fun _ a b => a.2.not_ge b.2.le)).lower
  unfold Frame.area budget
  have s := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) F.pos.m)
    (show F.pos.s ≤ 1 by linarith [F.pos.shi,F.pos.psmall])
  linarith only [s,dm,F.pos.sp,F.pos.mlarge, mul_nonneg (rate_pos F).le dp,
    mul_le_mul_of_nonneg_right hi dp,mul_le_mul_of_nonneg_right td dp,
    congrArg (fun x => x*(H-d)) shift]

end SquarePacking.WastedSpace.ThreeAngles
