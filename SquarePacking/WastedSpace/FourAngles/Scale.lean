module

public import SquarePacking.WastedSpace.FourAngles.ExtendedRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Scales for the reset layers -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

def xi (f : Frame) := eta f ^ 3
def repeats (f : Frame) := ⌈1 / eta f⌉₊
def resetWidth (f : Frame) := (f.m : ℝ) - 1 + 10 * xi f
def startWidth (f : Frame) := target f (slack f.t) 0
def band (f : Frame) (w : ℝ) := Icc w (w + 4 * f.t)

structure Scale (f : Frame) : Prop where
  tm : f.t * f.m = 1
  tiny : eta f ≤ 1 / 256

variable {f : Frame}

theorem xi_pos (f : Frame) : 0 < xi f := pow_pos (eta_pos f) _

theorem xi_eta (f : Frame) : xi f * eta f = f.p := by
  rw [← eta_fourth f]
  unfold xi
  ring

theorem N_bounds (f : Frame) : 1 ≤ repeats f * eta f ∧ repeats f * eta f ≤ 2 := by
  have a := (div_le_iff₀ (eta_pos f)).mp (Nat.le_ceil (1 / eta f))
  have b := (lt_div_iff₀ (eta_pos f)).mp
    (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (one_div_pos.mpr (eta_pos f)).le))
  exact ⟨a, by unfold repeats; linarith [eta_le f]⟩

theorem N_pos (f : Frame) : 0 < (repeats f : ℝ) :=
  pos_of_mul_pos_left (zero_lt_one.trans_le (N_bounds f).1) (eta_pos f).le

theorem Np (f : Frame) : repeats f * f.p ≤ 2 * xi f := by
  rw [← xi_eta f]
  linarith only [mul_le_mul_of_nonneg_right (N_bounds f).2 (xi_pos f).le]

theorem t_p2 (f : Frame) : f.t ≤ f.p ^ 2 := by
  linarith only [f.psq,Layer.t_sq f,f.ht]

namespace Scale

variable (h : Scale f)
include h

theorem small : eta f ≤ 1 / 64 := by linarith [h.tiny]
theorem slope : f.t ≤ 1 / 100000000 := short_slope h.small

theorem px : 256 * f.p ≤ xi f := by
  linarith only [xi_eta f,mul_le_mul_of_nonneg_left h.tiny (xi_pos f).le]

theorem xs : xi f ≤ 1 / 1000000 := by
  unfold xi
  linarith only [pow_le_pow_left₀ (eta_pos f).le h.tiny 3]

theorem start : startWidth f ∈ Icc ((f.m : ℝ) - 1) (resetWidth f - 4 * f.t) := by
  have a := slack_bounds f.ht h.slope
  have b := slack_charge h.slope
  unfold startWidth target resetWidth
  constructor <;> linarith only [a.1,b,h.px,f.ht,f.t_le,
    mul_le_mul_of_nonneg_left h.tiny f.pnn]

theorem wide {W : ℝ} (w : W ∈ band f (resetWidth f)) :
    W ∈ Icc ((f.m : ℝ) - 1) (f.m : ℝ) := by
  obtain ⟨a,b⟩ := w
  unfold resetWidth at a b
  constructor <;> linarith only [a,b,h.xs,xi_pos f,h.slope]

theorem mass : 1 ≤ (f.m : ℝ) * xi f := by
  linarith only [f.mp, mul_le_mul_of_nonneg_left h.px (Nat.cast_nonneg (α := ℝ) f.m)]

end Scale

end SquarePacking.WastedSpace.FourAngles
