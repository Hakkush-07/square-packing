module

public import SquarePacking.WastedSpace.FourAngles.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Rounding the stack height at a prescribed distance below an integer -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame} {Δ L : ℝ}

theorem D_sq (f : Frame) : (f.D - 1) * (f.D + 1) = f.t ^ 2 := by
  linear_combination f.D * f.Dformula + (1 + f.t^2) * f.CD

theorem D_pos (f : Frame) : 0 < f.D - 1 := by
  apply pos_of_mul_pos_left _ (show 0 ≤ f.D + 1 by linarith [f.Dlo])
  rw [D_sq]
  exact pow_pos f.ht _

/-- Use the least height at least (Δ+t)/(D−1) with h+Δ integral. -/
theorem stack_height (h : Scale f) (dp : 0 < Δ) (du : Δ ≤ 1) :
    ∃ n : ℕ, let y := (n : ℝ) - Δ
             0 ≤ y ∧ y ≤ 2 * Δ * (f.m : ℝ) ^ 2 + 5 * f.m ∧
             n + f.t ≤ y * f.D ∧ y * f.D ≤ n + f.t + (f.D - 1) := by
  let a := (Δ + f.t) / (f.D - 1)
  have ap : 0 < a := div_pos (add_pos dp f.ht) (D_pos f)
  let n := ⌈a+Δ⌉₊
  have hi : (n : ℝ) < a + Δ + 1 := Nat.ceil_lt_add_one (add_pos ap dp).le
  have lo : a + Δ ≤ n := Nat.le_ceil _
  have e : a * (f.D-1) = Δ + f.t := div_mul_cancel₀ _ (D_pos f).ne'
  have exact_a : a = (Δ + f.t) * (f.D + 1) * (f.m : ℝ)^2 := by
    have b : a*f.t^2 = (Δ+f.t)*(f.D+1) := by
      rw [← D_sq,← mul_assoc,e]
    rw [← b,mul_assoc,← mul_pow,h.tm]
    ring
  have dt : f.t^2 ≤ f.t := by linarith [Layer.t_sq f,f.ht]
  have upper : (Δ + f.t)*(f.D+1) ≤ 2*Δ + 4*f.t := by
    linarith only [mul_le_mul_of_nonneg_left f.Dhi (add_pos dp f.ht).le,dt,f.ht,
      mul_le_of_le_one_left (sq_nonneg f.t) du,
      mul_le_of_le_one_right (sq_nonneg f.t) (show f.t ≤ 1 by linarith [f.small])]
  refine ⟨n,by linarith,?_,?_,?_⟩
  · linarith only [exact_a,hi,f.mlarge,mul_le_mul_of_nonneg_right upper
      (sq_nonneg (f.m : ℝ)), congrArg (fun z => z * (f.m : ℝ)) h.tm]
  · linarith only [mul_le_mul_of_nonneg_right lo (D_pos f).le,e]
  · linarith only [mul_lt_mul_of_pos_right hi (D_pos f),e]

theorem board (h : Scale f) (k : ℕ) (dp : 0 < Δ) (du : Δ ≤ 1)
    (split : L = (k : ℝ) + 1 - Δ) (room : 8 * (f.m : ℝ) ^ 2 ≤ L) :
    orientationWaste 4 L ≤ 2 * L * f.t +
      4 * (rate f * (2 * Δ * (f.m : ℝ)^2 + 5 * f.m) + 50 * f.m) + 2 * L * f.t^2 := by
  obtain ⟨n,yp,yu,lo,hi⟩ := stack_height h dp du
  let y := (n : ℝ) - Δ
  have sm : y ≤ 3*(f.m : ℝ)^2 := by
    change y ≤ 2*Δ*(f.m : ℝ)^2 + 5*f.m at yu
    linarith only [yu,mul_le_mul_of_nonneg_right du (sq_nonneg (f.m : ℝ)),
      mul_le_mul_of_nonneg_left f.mlarge (Nat.cast_nonneg (α := ℝ) f.m),f.mlarge]
  have mm := mul_le_mul_of_nonneg_left f.mlarge (Nat.cast_nonneg (α := ℝ) f.m)
  have g : (n : ℝ) ≤ k + (1 : ℝ) := by unfold y at sm; linarith [f.mlarge]
  have nn : n ≤ k+1 := by exact_mod_cast g
  have B : L = ((k+1-n : ℕ) : ℝ) + y := by
    rw [Nat.cast_sub nn,Nat.cast_add,Nat.cast_one]
    unfold y
    linarith
  have w := (h.wide (W := resetWidth f) ⟨le_rfl,by linarith [f.ht]⟩).2
  refine rounded_square f B (show 0 ≤ startWidth f by linarith [h.start.1,f.mlarge])
    ?_ lo hi ?_
  · have a : f.t*y ≤ y := mul_le_of_le_one_left yp (by linarith [f.small])
    linarith only [B,a,sm,room,mm,w,h.start.2,f.ht,f.mlarge]
  · intro u hu W hW
    apply (wall h hW hu.1).lower
    exact sub_le_sub_left (by
      linarith only [mul_le_mul_of_nonneg_left (hu.2.trans yu) (rate_pos f).le]) _

end SquarePacking.WastedSpace.FourAngles
