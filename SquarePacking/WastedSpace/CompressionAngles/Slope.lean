module

public import SquarePacking.WastedSpace.CompressionAngles.Angles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Controlling the slope correction in the cut -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

namespace Tilt

variable {q : ℝ} {W : ℕ} (a : Tilt q W)

theorem cp : 0 < a.c := by linarith [a.cl]
theorem dp : 0 < a.d := pos_of_mul_pos_right (a.cd.symm ▸ one_pos) a.cp.le
theorem d1 : 1 ≤ a.d := by linarith [a.cd, mul_le_of_le_one_left a.dp.le a.cu.le]
theorem d2 : a.d < 2 := by
  apply lt_of_mul_lt_mul_left _ a.cp.le
  linarith [a.cd, a.cl]
theorem pp : 0 < a.p := pos_of_mul_pos_left (a.pc.symm ▸ a.sp) a.cp.le

def period (f : Frame) := (1 - a.c) / (f.t * a.d)

theorem period_pos (f : Frame) : 0 < a.period f :=
  div_pos (sub_pos.mpr a.cu) (mul_pos f.ht a.dp)

/-- The correction is (1-c)²/μ. Its size is small enough to preserve
the wall width estimates. -/
theorem correction (f : Frame) (slope : 4 ≤ f.t * q ^ 5) :
    let u := a.p - a.period f * (a.d - 1)
    0 < u ∧ (a.p - u) * q ^ 3 ≤ 6 / 5 := by
  intro u
  have hq := a.large
  have qp : 0 < q := by linarith
  have eq : a.p - u = (1 - a.c) ^ 2 / f.t := by
    unfold u period
    rw [sub_sub_cancel, show a.d - 1 = a.d * (1 - a.c) by linarith [a.cd]]
    have t := f.ht
    have d := a.dp
    field_simp
  have gap : (a.p - u) * q ^ 3 ≤ 6 / 5 := by
    rw [eq, div_mul_eq_mul_div, div_le_iff₀ f.ht]
    apply le_of_mul_le_mul_right _ (pow_pos qp 5)
    linarith only [slope, pow_le_pow_left₀ (by linarith [a.dl]) a.du 2]
  refine ⟨pos_of_mul_pos_left ?_ (pow_nonneg qp.le 3), gap⟩
  linarith only [mul_le_mul_of_nonneg_right a.pl qp.le, hq, gap]

theorem first_level (w : ℝ) (hi : w ≤ W + 1) :
    (w - (W + 9 : ℝ) * a.c - a.s) / (1 - a.c) ≤ 20 * q ^ 3 := by
  rw [div_le_iff₀ (sub_pos.mpr a.cu)]
  have qp : 0 < q := by linarith [a.large]
  apply le_of_mul_le_mul_right _ qp
  have t := mul_le_mul_of_nonneg_right a.start qp.le
  rw [sub_mul, div_mul_cancel₀ _ qp.ne'] at t
  linarith only [t, mul_le_mul_of_nonneg_right hi qp.le, a.dl]

theorem size : ((W : ℝ) + 9) * a.p ≤ 15 * q ^ 2 := by
  have t := a.large
  have sq : 9 ≤ q ^ 4 := by
    linarith [le_self_pow₀ (by linarith : 1 ≤ q) (by decide : 4 ≠ 0)]
  have h : (W : ℝ) + 9 ≤ 5 * q ^ 4 := by linarith [a.scale]
  linarith only [mul_le_mul_of_nonneg_right h a.pp.le,
    mul_le_mul_of_nonneg_right a.pu (sq_nonneg q)]

end Tilt

end SquarePacking.WastedSpace.CompressionAngles
