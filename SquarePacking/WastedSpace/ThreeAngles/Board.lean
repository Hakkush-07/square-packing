module

public import SquarePacking.WastedSpace.ThreeAngles.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two bands, four end walls and a common choice of slopes -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase

open FourAngles (Scale)

variable {F : Layout} {x Δ L : ℝ}

theorem width_eq (h : Scale F.neg) : (F.pos.m : ℝ) = 3/2 * F.neg.m := by
  apply mul_left_cancel₀ F.neg.ht.ne'
  linarith only [F.tm,h.tm]

theorem board (h : Scale F.neg) (k : ℕ) (dp : 0 < Δ) (du : Δ ≤ 1)
    (split : L = (k : ℝ) + 1 - Δ) (room : 8 * (F.neg.m : ℝ) ^ 2 ≤ L) :
    orientationWaste 3 L ≤ 2 * L * F.neg.t +
      4 * (rate F * (2 * Δ * (F.neg.m : ℝ)^2 + 5 * F.neg.m) + 50 * F.pos.m) +
        2 * L * F.neg.t^2 := by
  obtain ⟨n,yp,yu,lo,hi⟩ := FourAngles.stack_height h dp du
  let y := (n : ℝ) - Δ
  have sm : y ≤ 3*(F.neg.m : ℝ)^2 := by
    change y ≤ 2*Δ*(F.neg.m : ℝ)^2 + 5*F.neg.m at yu
    linarith only [yu,mul_le_mul_of_nonneg_right du (sq_nonneg (F.neg.m : ℝ)),
      mul_le_mul_of_nonneg_left F.neg.mlarge (Nat.cast_nonneg (α := ℝ) F.neg.m),F.neg.mlarge]
  have mm := mul_le_mul_of_nonneg_left F.neg.mlarge (Nat.cast_nonneg (α := ℝ) F.neg.m)
  have g : (n : ℝ) ≤ k + (1 : ℝ) := by unfold y at sm; linarith [F.neg.mlarge]
  have nn : n ≤ k+1 := by exact_mod_cast g
  have B : L = ((k+1-n : ℕ) : ℝ) + y := by
    rw [Nat.cast_sub nn,Nat.cast_add,Nat.cast_one]
    unfold y
    linarith
  obtain ⟨a,b⟩ := window_bounds (F := F) (W := target F 0)
    (by norm_num : (0 : ℝ) ∈ Icc 0 2) ⟨le_rfl,by linarith [F.neg.ht]⟩
  refine FourAngles.rounded_square_for F.neg (angles F) (angles_card F)
    (by simp [angles]) (by simp [angles]) B
    (show 0 ≤ target F 0 by linarith [F.pos.mlarge]) ?_ lo hi ?_
  · have e : F.neg.t*y ≤ y := mul_le_of_le_one_left yp (by linarith [F.small])
    linarith only [B,e,sm,room,mm,b,width_eq h,F.neg.mlarge]
  · intro u hu W hW
    apply (wall hW hu.1).lower
    exact sub_le_sub_left (by
      linarith only [mul_le_mul_of_nonneg_left (hu.2.trans yu) (rate_pos F).le]) _

theorem frame (m : ℕ) (big : (512 : ℝ) ^ 8 ≤ m) :
    ∃ f : Frame, Scale f ∧ f.m = m := by
  obtain ⟨f,e,_,tm,_⟩ := FourAngles.reciprocal_frame m
    (by exact_mod_cast (show (100000000 : ℝ) ≤ m by linarith only [big]))
  rw [← e] at big
  refine ⟨f,⟨tm,FourAngles.eta_of_slope (by norm_num) ?_⟩,e⟩
  linarith only [tm,mul_le_mul_of_nonneg_left big f.ht.le]

/-- Rounding the reciprocal of the wall slope to an even number gives
an integral number of slots for both frames. -/
theorem choose_layout (big : 512 ≤ x) :
    ∃ G : Layout, Scale G.neg ∧ (G.neg.m : ℝ) ∈ Icc (x^8) (x^8 + 2) := by
  let n := ⌈x^8/2⌉₊
  have lo : x^8/2 ≤ (n : ℝ) := Nat.le_ceil _
  have hi : (n : ℝ) < x^8/2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have a := pow_le_pow_left₀ (by norm_num) big 8
  obtain ⟨f,hf,ef⟩ := frame (3*n) (by push_cast; linarith only [lo,a])
  obtain ⟨g,hg,eg⟩ := frame (2*n) (by push_cast; linarith only [lo,a])
  have ratio : g.t = 3/2*f.t := by
    have p : 0 < (n : ℝ) := by linarith only [a,lo]
    apply mul_right_cancel₀ p.ne'
    have q := hf.tm
    have t := hg.tm
    rw [ef] at q
    rw [eg] at t
    push_cast at q t
    linarith only [q,t]
  refine ⟨⟨f,g,hf,ratio⟩,hg,?_⟩
  change (g.m : ℝ) ∈ _
  rw [eg]
  push_cast
  constructor <;> linarith only [lo,hi]

end SquarePacking.WastedSpace.ThreeAngles
