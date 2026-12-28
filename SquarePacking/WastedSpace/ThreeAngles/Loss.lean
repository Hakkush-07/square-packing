module

public import SquarePacking.WastedSpace.ThreeAngles.Tops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Counting ordinary tiles against the remaining area -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (budget remaining eta)

variable {F : Layout}

/-- Complete a square at d = 1/t = 2m/3. The H term disappears thanks to
the upright column at the left of the translated wall. -/
theorem step (F : Layout) (W H v v' b d : ℝ) :
    budget F.pos.m F.neg.t F.pos.s W H v -
      budget F.pos.m F.neg.t F.pos.s (W-1+F.neg.t*d) (H-d) v' -
      (F.pos.m * b + (H-d-1)) =
    (W - (F.pos.m - 1 : ℝ))*d +
      F.pos.m*(d-b-(2/3+v'-v)/2) + F.neg.t/2*(d-2/3*F.pos.m)^2 + 1 := by
  unfold budget
  linear_combination (2/3*d - 2/9*F.pos.m) * F.tm

theorem Layout.mass (F : Layout) : 1 ≤ F.pos.m * F.pos.p * eta F.pos := by
  linarith only [F.scale.tm,
    mul_le_mul_of_nonneg_left (FourAngles.t_p2 F.pos) (Nat.cast_nonneg (α := ℝ) F.pos.m),
    mul_le_mul_of_nonneg_left (FourAngles.p_le_eta F.pos)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) F.pos.m) F.pos.pnn)]

def price (left : Bool) : ℝ := if left then 17/9 else 5/3

def charge (F : Layout) (left : Bool) (u : ℝ) :=
  F.pos.m * F.pos.p * (price left + 2/3*u) + 1300

namespace Layer.Scheduled

variable {l : Layer F} {W : ℝ} (h : l.Scheduled W)
include h

theorem deviation : |l.rise - 2/3*F.pos.m| ≤ 2 * (F.pos.m : ℝ) * F.pos.p := by
  have n := Nat.cast_nonneg (α := ℝ) F.pos.m
  have a := mul_le_mul_of_nonneg_left h.close.1 n
  have b := mul_le_mul_of_nonneg_left h.close.2 n
  have eq := congrArg (fun z => z*(l.b : ℝ)) F.tm
  rw [abs_le]
  constructor <;> linarith only [a,b,eq,(shift l).1,(shift l).2,F.pos.mp]

theorem loss (H : ℝ) :
    budget F.pos.m F.neg.t F.pos.s W H l.v -
      budget F.pos.m F.neg.t F.pos.s (W-1+F.neg.t*l.rise) (H-l.rise) l.next -
      (F.pos.m * (l.b : ℝ) + (H-l.rise-1)) ≤ charge F l.left l.u := by
  have n := Nat.cast_nonneg (α := ℝ) F.pos.m
  have p : F.pos.m * F.pos.p ^ 2 ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_left (FourAngles.Layer.p_sq F.pos) n,F.scale.tm]
  have d := abs_le.mp h.deviation
  have lin : F.pos.p*(l.v-1/2)*(l.rise-2/3*F.pos.m) ≤ 6 := by
    have a := mul_nonneg F.pos.pnn l.v_bounds.1
    linarith only [mul_le_mul_of_nonneg_left d.2 a,
      mul_le_mul_of_nonneg_left d.1 F.pos.pnn,
      mul_le_mul_of_nonneg_left l.v_bounds.2 (mul_nonneg n (sq_nonneg F.pos.p)),p]
  have quad : F.neg.t/2*(l.rise-2/3*F.pos.m)^2 ≤ 6 := by
    have g := pow_le_pow_left₀ (abs_nonneg _) h.deviation 2
    rw [sq_abs] at g
    linarith only [mul_le_mul_of_nonneg_left g F.neg.ht.le,p,
      congrArg (fun z => z*F.pos.m*F.pos.p^2) F.tm]
  have a := h.width.2
  unfold target at a
  have rp : 0 ≤ l.rise := by linarith [h.rise_bounds.1,F.pos.mlarge]
  have w := mul_le_mul_of_nonneg_right a rp
  have b := mul_le_mul_of_nonneg_left l.slopes.2.2 n
  have t := mul_le_mul_of_nonneg_left h.rise_bounds.2 F.neg.ht.le
  rw [ThreeAngles.step]
  unfold charge price
  simp only [rise,level,next,change,v] at lin quad w t ⊢
  cases e : l.left <;> simp only [e,Bool.false_eq_true,↓reduceIte] at lin quad w t ⊢ <;>
    linarith only [lin,quad,w,t,b,F.tm]

end Layer.Scheduled

def Fills (F : Layout) (W H v loss : ℝ) : Prop :=
  Fits (angles F : Set ℝ) (remaining F.neg.t W H ((F.pos.s - F.pos.t*v) * ·))
    (budget F.pos.m F.neg.t F.pos.s W H v - loss)

theorem Fills.weaken {W H v a b : ℝ} (h : Fills F W H v a) (e : a ≤ b) :
    Fills F W H v b := Fits.lower h (sub_le_sub_left e _)

end SquarePacking.WastedSpace.ThreeAngles
