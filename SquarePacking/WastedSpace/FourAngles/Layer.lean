module

public import SquarePacking.WastedSpace.FourAngles.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two ordinary layers of a four-orientation staircase -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

/-- An ordinary layer at drift u. The row count b will be chosen by rounding
the width at the next cut. Here we need only a lower bound on b. -/
structure Layer (f : Frame) where
  left : Bool
  u : ℝ
  lo : 0 ≤ u
  hi : u ≤ 1 / 4
  b : ℕ
  tall : 3 * (f.m : ℝ) ≤ 4 * b

namespace Layer

variable {f : Frame} (l : Layer f)

/-- The right rows have slope s, and the left rows have slope s − t. -/
def angle : ℝ := if l.left then Real.arctan f.σ else f.γ
def slope : ℝ := if l.left then f.σ else f.s
def C := Real.cos l.angle
def P := Real.sin l.angle
def shear := f.t * l.u
def σ := l.slope - l.shear
def pitch := 1 / l.C + 5 * f.t ^ 2
def width := l.C + l.P * l.σ
def step := 1 / l.width
def Y (z : Point) := z.2 - l.σ * z.1

theorem angle_mem : l.angle ∈ angles f := by
  unfold angle
  split <;> simp [angles]

theorem unit : l.C ^ 2 + l.P ^ 2 = 1 := Real.cos_sq_add_sin_sq _

theorem cp : 0 < l.C := by
  unfold C angle
  split
  · exact Real.cos_arctan_pos _
  · rw [f.cos_eq]
    exact f.cpos

theorem cle : l.C ≤ 1 := Real.cos_le_one _
theorem ple : l.P ≤ 1 := Real.sin_le_one _

theorem sin_eq : l.C * l.slope = l.P := by
  unfold C P angle slope
  split
  · rw [Real.cos_arctan, Real.sin_arctan]
    ring
  · rw [f.cos_eq]
    exact f.cs

theorem slope_lo : 2 * f.t ≤ l.slope := by
  unfold slope Frame.σ
  split <;> linarith [f.t_le, f.ht, f.slo]

theorem slope_hi : l.slope ≤ f.s := by
  unfold slope Frame.σ
  split <;> linarith [f.ht]

theorem pp : 0 < l.P := by
  rw [← l.sin_eq]
  exact mul_pos l.cp (by linarith [l.slope_lo, f.ht])

theorem shear_nn : 0 ≤ l.shear := mul_nonneg f.ht.le l.lo

theorem shear_le : l.shear ≤ f.t :=
  mul_le_of_le_one_right f.ht.le (by linarith [l.hi])

theorem σp : 0 < l.σ := by
  unfold σ
  linarith [l.slope_lo, l.shear_le, f.ht]

theorem σle : l.σ ≤ f.s := (sub_le_self _ l.shear_nn).trans l.slope_hi

theorem det_pos : 0 < 1 - f.t * l.σ := by
  have h : l.σ ≤ 1 := by linarith [l.σle, f.shi, f.psmall]
  linarith [mul_le_of_le_one_right f.ht.le h, f.small]

theorem clo : f.c ≤ l.C := by
  have hp : 0 ≤ l.slope := by linarith [l.slope_lo, f.ht]
  by_contra! h
  have a : l.P ≤ f.p := by
    rw [← l.sin_eq, ← f.cs]
    exact mul_le_mul h.le l.slope_hi hp f.cpos.le
  nlinarith only [l.unit, f.unit, pow_le_pow_left₀ l.pp.le a 2, l.cp, h]

theorem width_lo : 1 ≤ l.width := by
  have a : l.P ≤ (1 + l.C) * l.σ := by
    rw [← l.sin_eq]
    unfold σ
    linarith [mul_le_of_le_one_left l.shear_nn l.cle, l.slope_lo, l.shear_le]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + l.C by linarith [l.cp])
  unfold width
  nlinarith only [mul_le_mul_of_nonneg_left a l.pp.le, l.unit]

theorem width_step : l.width * l.step = 1 :=
  mul_one_div_cancel (zero_lt_one.trans_le l.width_lo).ne'

theorem step_pos : 0 < l.step := one_div_pos.mpr (zero_lt_one.trans_le l.width_lo)
theorem step_le : l.step ≤ 1 := by
  rw [step, div_le_iff₀ (zero_lt_one.trans_le l.width_lo), one_mul]
  exact l.width_lo

theorem step_lo : l.C ≤ l.step := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le l.width_lo)
  rw [l.width_step]
  unfold width σ
  have e := congrArg (fun x => l.P * x) l.sin_eq
  linarith only [l.unit, e, mul_nonneg (mul_nonneg l.cp.le l.pp.le) l.shear_nn]

theorem pitch_pos : 0 < l.pitch := by
  unfold pitch
  exact add_pos_of_pos_of_nonneg (one_div_pos.mpr l.cp) (by positivity)

theorem pitch_unit : l.pitch * l.C = 1 + 5 * f.t ^ 2 * l.C := by
  unfold pitch
  rw [add_mul, one_div_mul_cancel l.cp.ne']

theorem width_pitch : l.width ≤ l.pitch := by
  apply le_of_mul_le_mul_right _ l.cp
  rw [l.pitch_unit]
  have h := mul_le_mul_of_nonneg_left l.step_lo (zero_le_one.trans l.width_lo)
  rw [l.width_step] at h
  exact h.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) l.cp.le))

/-- Slot j has a column tile in row i just when j < omitted i. The cut
is left uncapped, so the rule still works for a completely empty row. -/
def rate := f.m * (1 + l.u * f.p) / l.b
def omitted (i : ℕ) := ⌊l.rate * i⌋₊
def first (j : ℕ) := ⌈((j : ℝ) + 1) / l.rate⌉₊
def offset (i : ℕ) : ℕ := if l.left then l.omitted i else 0

theorem bp : 0 < (l.b : ℝ) := by linarith [f.mlarge, l.tall]

theorem rate_pos : 0 < l.rate := by
  exact div_pos (mul_pos (by linarith [f.mlarge])
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg l.lo f.pnn))) l.bp

theorem rate_le : l.rate ≤ 2 := by
  apply (div_le_iff₀ l.bp).mpr
  have up := mul_le_of_le_one_left f.pnn (show l.u ≤ 1 by linarith [l.hi])
  have h : 1 + l.u * f.p ≤ 3 / 2 := by linarith [f.psmall]
  linarith only [l.tall, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) f.m)]

theorem omitted_iff {i j : ℕ} : j < l.omitted i ↔ l.first j ≤ i := by
  change j + 1 ≤ ⌊l.rate * i⌋₊ ↔ ⌈((j : ℝ) + 1) / l.rate⌉₊ ≤ i
  rw [Nat.le_floor_iff (mul_nonneg l.rate_pos.le (Nat.cast_nonneg i)), Nat.ceil_le,
    div_le_iff₀ l.rate_pos, mul_comm l.rate]
  push_cast
  rfl

theorem offset_bound {i k : ℕ} (ik : i ≤ k) :
    (l.offset k : ℝ) - l.offset i ≤ 2 * ((k : ℝ) - i) := by
  unfold offset
  split
  · have h : l.omitted k < l.omitted i + 2 * (k - i) + 1 := by
      have b := Nat.floor_le (mul_nonneg l.rate_pos.le (Nat.cast_nonneg (α := ℝ) k))
      have c := Nat.lt_floor_add_one (l.rate * i)
      have d := mul_le_mul_of_nonneg_right l.rate_le (sub_nonneg.mpr
        (show (i : ℝ) ≤ k by exact_mod_cast ik))
      have e : (l.omitted k : ℝ) < l.omitted i + 2 * ((k : ℝ) - i) + 1 := by
        unfold omitted
        linarith
      rw [← Nat.cast_sub ik] at e
      exact_mod_cast e
    have : l.omitted k ≤ l.omitted i + 2 * (k - i) := by omega
    have h' := Nat.cast_le (α := ℝ) |>.mpr this
    push_cast [Nat.cast_sub ik] at h'
    linarith
  · push_cast
    linarith [show (i : ℝ) ≤ k by exact_mod_cast ik]

end Layer

end SquarePacking.WastedSpace.FourAngles
