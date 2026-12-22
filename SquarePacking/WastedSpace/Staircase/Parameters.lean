module

public import SquarePacking.WastedSpace.Staircase.Spacing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The parameters of a repeating staircase block

The trigonometric identities determine all the spacing bounds. The ceiling
rule works uniformly in the incoming width, including at exact ties.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

/-- The central stacks use angle β and slope t = −tan β. The positive angle γ
is shared by both staircase layers. The slack in the upper bound on m
allows the wall to be slightly less steep than the columns. -/
structure Frame where
  t : ℝ
  β : ℝ
  γ : ℝ
  m : ℕ
  ht : 0 < t
  small : t ≤ 1 / 1000000
  cos_pos : 0 < Real.cos β
  sin_eq : Real.sin β = -t * Real.cos β
  cos_eq : Real.cos γ = 1 - t
  sin_nn : 0 ≤ Real.sin γ
  mlo : 1 ≤ t * m
  size : t * m ≤ 1 + Real.sin γ / 2

namespace Frame

variable (f : Frame)

def c := 1 - f.t
def p := Real.sin f.γ
def a := 1 / f.c
def s := f.p * f.a
def σ := f.s - f.t
def C := Real.cos f.β
def D := 1 / f.C
def d := 1 / (f.a - f.p * f.t)
def pitch := f.a + 10 * f.t ^ 2
def w := f.c * f.m + 6 * f.p
def M := f.m * f.a + 4 * f.p
def H (r : ℕ) := f.M + r + 4 * f.p
def rise (r : ℕ) := f.H r + 2 * f.s

theorem cpos : 0 < f.c := by unfold c; linarith [f.small]
theorem cle : f.c ≤ 1 := by unfold c; linarith [f.ht]
theorem pnn : 0 ≤ f.p := f.sin_nn
theorem unit : f.c ^ 2 + f.p ^ 2 = 1 := by
  rw [show f.c = Real.cos f.γ from f.cos_eq.symm]
  exact Real.cos_sq_add_sin_sq _
theorem psq : f.p ^ 2 = 2 * f.t - f.t ^ 2 := by
  have h := f.unit
  unfold c at h
  linarith
theorem psmall : f.p ≤ 1 / 500 := by nlinarith [f.psq, f.small, sq_nonneg f.t]
theorem t_le : 100 * f.t ≤ f.p := by
  have h : f.t ≤ f.p ^ 2 := by nlinarith [f.psq, f.ht, f.small]
  nlinarith [f.psmall, f.pnn]
theorem pp : 0 < f.p := by linarith [f.t_le, f.ht]

theorem mhi : f.t * f.m ≤ 1 + f.p / 2 := f.size

theorem ca : f.c * f.a = 1 := by unfold a; exact mul_one_div_cancel f.cpos.ne'
theorem cs : f.c * f.s = f.p := by unfold s; linear_combination f.p * f.ca
theorem slope : f.c + f.s * f.p = f.a := by
  unfold s
  linear_combination f.a * f.unit - f.c * f.ca
theorem alo : 1 + f.t ≤ f.a := by
  apply le_of_mul_le_mul_left _ f.cpos
  rw [f.ca]
  unfold c
  nlinarith [sq_nonneg f.t]
theorem ahi : f.a ≤ 1 + f.t + 2 * f.t ^ 2 := by
  apply le_of_mul_le_mul_left _ f.cpos
  rw [f.ca]
  unfold c
  linarith [mul_le_mul_of_nonneg_right f.small (sq_nonneg f.t), sq_nonneg f.t]
theorem amax : f.a ≤ 11 / 10 := by
  nlinarith [f.ahi, f.ht, f.small]
theorem ap : 0 < f.a := by linarith [f.alo, f.ht]
theorem slo : f.p ≤ f.s :=
  le_mul_of_one_le_right f.pnn (by linarith [f.alo, f.ht] : 1 ≤ f.a)
theorem shi : f.s ≤ 11 / 10 * f.p := by
  unfold s; rw [mul_comm]; exact mul_le_mul_of_nonneg_right f.amax f.pnn
theorem sp : 0 < f.s := f.pp.trans_le f.slo
theorem σp : 0 < f.σ := by unfold σ; linarith [f.slo, f.t_le, f.ht]
theorem step_lo : 1 ≤ f.a - f.p * f.t := by
  linarith [f.alo, mul_le_mul_of_nonneg_right f.psmall f.ht.le, f.ht]
theorem dp : 0 < f.d := one_div_pos.mpr (zero_lt_one.trans_le f.step_lo)
theorem dle : f.d ≤ 1 := by
  unfold d; rw [div_le_iff₀ (zero_lt_one.trans_le f.step_lo)]; linarith [f.step_lo]
theorem step : (f.a - f.p * f.t) * f.d = 1 := mul_one_div_cancel
  (zero_lt_one.trans_le f.step_lo).ne'
theorem dsub : f.d - f.c = f.p * f.t * f.c * f.d := by
  linear_combination f.c * f.step - f.d * f.ca
theorem dc : f.c ≤ f.d := by
  rw [← sub_nonneg, f.dsub]
  exact mul_nonneg (mul_nonneg (mul_nonneg f.pnn f.ht.le) f.cpos.le) f.dp.le
theorem dub : f.d ≤ f.c + f.p * f.t := by
  have h := mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg f.pnn f.ht.le) f.cpos.le) f.dle
  linarith [f.dsub, mul_le_of_le_one_right (mul_nonneg f.pnn f.ht.le) f.cle]
theorem pitch_lo : 1 ≤ f.pitch := by unfold pitch; nlinarith [f.alo, f.ht]
theorem pitch_hi : f.pitch ≤ 1 + f.t + 12 * f.t ^ 2 := by unfold pitch; linarith [f.ahi]

theorem Cp : 0 < f.C := f.cos_pos
theorem Cle : f.C ≤ 1 := Real.cos_le_one _
theorem CD : f.C * f.D = 1 := mul_one_div_cancel f.Cp.ne'
theorem Csq : (1 + f.t ^ 2) * f.C ^ 2 = 1 := by
  have h := Real.cos_sq_add_sin_sq f.β
  rw [f.sin_eq] at h
  unfold C; linarith
theorem Dformula : f.D = (1 + f.t ^ 2) * f.C := by
  apply mul_left_cancel₀ f.Cp.ne'
  linarith [f.CD, f.Csq]
theorem Dlo : 1 ≤ f.D := by
  apply le_of_mul_le_mul_left _ f.Cp
  rw [f.CD, mul_one]; exact f.Cle
theorem Dhi : f.D ≤ 1 + f.t ^ 2 := by
  rw [f.Dformula]
  exact mul_le_of_le_one_right (by positivity) f.Cle

theorem mlarge : 1000 ≤ (f.m : ℝ) := by
  linarith [f.mlo, mul_le_mul_of_nonneg_right f.small (Nat.cast_nonneg f.m)]
theorem mp : 100 ≤ f.m * f.p := by
  linarith [f.mlo, mul_le_mul_of_nonneg_right f.t_le (Nat.cast_nonneg f.m)]
theorem mt2 : (f.m : ℝ) * f.t ^ 2 ≤ 2 * f.t := by
  linarith [mul_le_mul_of_nonneg_left f.mhi f.ht.le,
    mul_le_mul_of_nonneg_left f.psmall f.ht.le, f.ht]
theorem cm : f.c * f.m = f.m - f.t * f.m := by unfold c; ring
theorem wlo : (f.m : ℝ) - 1 + 5 * f.p ≤ f.w := by
  unfold w; linarith [f.cm, f.mhi, f.t_le, f.ht]
theorem whi : f.w ≤ (f.m : ℝ) - 1 + 6 * f.p := by
  unfold w; linarith [f.cm, f.mlo]
theorem Mlo : (f.m : ℝ) + 1 + 4 * f.p ≤ f.M := by
  unfold M; linarith [f.mlo, mul_le_mul_of_nonneg_left f.alo (Nat.cast_nonneg f.m)]
theorem Mhi : f.M ≤ (f.m : ℝ) + 1 + 5 * f.p := by
  unfold M
  linarith [f.mhi, f.mt2, mul_le_mul_of_nonneg_left f.ahi (Nat.cast_nonneg f.m),
    f.t_le, f.ht]
theorem tM : 1 ≤ f.t * f.M :=
  f.mlo.trans (mul_le_mul_of_nonneg_left (by linarith [f.Mlo, f.pnn]) f.ht.le)

end Frame

end SquarePacking.WastedSpace.Staircase
