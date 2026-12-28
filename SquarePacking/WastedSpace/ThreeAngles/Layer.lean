module

public import SquarePacking.WastedSpace.ThreeAngles.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both layers share the positive tilt -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase

structure Layer (F : Layout) where
  left : Bool
  u : ℝ
  lo : 0 ≤ u
  hi : u ≤ 1 / 4
  b : ℕ
  bp : 0 < (b : ℝ)

namespace Layer

variable {F : Layout} (l : Layer F)

/-- v is the positive slope lost at the incoming cut, in units of q. -/
def v := if l.left then l.u + 2/3 else l.u
def angle (_l : Layer F) : ℝ := F.pos.γ
def C (_l : Layer F) := F.pos.c
def P (_l : Layer F) := F.pos.p
def shear := F.pos.t * l.v
def σ := F.pos.s - l.shear
def pitch := 1 / l.C + 5 * F.pos.t ^ 2
def width := l.C + l.P * l.σ
def step := 1 / l.width
def Y (z : Point) := z.2 - l.σ * z.1

theorem v_bounds : l.v ∈ Icc (0 : ℝ) 1 := by
  unfold v
  split <;> constructor <;> linarith [l.lo,l.hi]

theorem angle_mem : l.angle ∈ angles F := by simp [angle,angles]

theorem unit : l.C ^ 2 + l.P ^ 2 = 1 := F.pos.unit
theorem cp : 0 < l.C := F.pos.cpos
theorem cle : l.C ≤ 1 := F.pos.cle
theorem ple : l.P ≤ 1 := by unfold P; linarith [F.pos.psmall]
theorem sin_eq : l.C * F.pos.s = l.P := F.pos.cs
theorem pp : 0 < l.P := F.pos.pp
theorem shear_nn : 0 ≤ l.shear := mul_nonneg F.pos.ht.le l.v_bounds.1
theorem shear_le : l.shear ≤ F.pos.t := mul_le_of_le_one_right F.pos.ht.le l.v_bounds.2

theorem σp : 0 < l.σ := by
  unfold σ
  linarith only [F.pos.slo,l.shear_le,F.pos.t_le,F.pos.ht]

theorem σle : l.σ ≤ F.pos.s := sub_le_self _ l.shear_nn

theorem det_pos : 0 < 1 - F.neg.t * l.σ := by
  linarith only [mul_le_of_le_one_right F.neg.ht.le
    (show l.σ ≤ 1 by linarith [l.σle,F.pos.shi,F.pos.psmall]), F.small]

theorem width_lo : 1 ≤ l.width := by
  unfold width σ C P
  linarith only [F.pos.step_lo,F.pos.slope,mul_le_mul_of_nonneg_left l.shear_le F.pos.pnn]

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

theorem pitch_unit : l.pitch * l.C = 1 + 5 * F.pos.t ^ 2 * l.C := by
  unfold pitch
  rw [add_mul, one_div_mul_cancel l.cp.ne']

theorem width_pitch : l.width ≤ l.pitch := by
  apply le_of_mul_le_mul_right _ l.cp
  rw [l.pitch_unit]
  have h := mul_le_mul_of_nonneg_left l.step_lo (zero_le_one.trans l.width_lo)
  rw [l.width_step] at h
  exact h.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) l.cp.le))


/-- The omitted slot count and the first row of a stack are inverse
roundings of a single rate. -/
def ratio := 1 + ((if l.left then 0 else 3/2) - l.v) * F.pos.p
def rate := 3 / 2 / l.ratio
def omitted (i : ℕ) := ⌊l.rate * i⌋₊
def first (j : ℕ) := ⌈((j : ℝ) + 1) / l.rate⌉₊
def offset (i : ℕ) : ℕ := if l.left then l.omitted i else 0

theorem ratio_bounds : l.ratio ∈ Icc (3/4 : ℝ) 2 := by
  have e := mul_le_of_le_one_left F.pos.pnn l.v_bounds.2
  have g := mul_nonneg l.v_bounds.1 F.pos.pnn
  unfold ratio
  split <;> constructor <;> linarith only [e,g,F.pos.psmall,F.pos.pnn]

theorem rate_pos : 0 < l.rate := div_pos (by norm_num) (by linarith [l.ratio_bounds.1])

theorem rate_le : l.rate ≤ 2 := by
  apply (div_le_iff₀ (by linarith [l.ratio_bounds.1] : 0 < l.ratio)).mpr
  linarith [l.ratio_bounds.1]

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

def Aligned (i n : ℕ) : Prop :=
  (n : ℝ) ≤ l.rate * i ∧ l.rate * i ≤ (n : ℝ) + 3

theorem aligned_row (i : ℕ) : l.Aligned i (l.omitted i) := by
  unfold Aligned omitted
  exact ⟨Nat.floor_le (mul_nonneg l.rate_pos.le (Nat.cast_nonneg _)),
    by linarith [Nat.lt_floor_add_one (l.rate * i)]⟩

theorem aligned_column (j : ℕ) : l.Aligned (l.first j) j := by
  have a : 0 ≤ ((j : ℝ) + 1) / l.rate := div_nonneg (by positivity) l.rate_pos.le
  have b : (j : ℝ) + 1 ≤ l.first j * l.rate :=
    (div_le_iff₀ l.rate_pos).mp (Nat.le_ceil _)
  have c : (l.first j : ℝ) - 1 < ((j : ℝ) + 1) / l.rate :=
    sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one a)
  constructor <;> linarith only [b,(lt_div_iff₀ l.rate_pos).mp c,l.rate_le]


theorem balance {i n : ℕ} (a : l.Aligned i n) :
    F.neg.t * i - l.ratio * (F.pos.t * n) ∈ Icc 0 (6 * F.pos.t) := by
  have p : 0 < l.ratio := by linarith [l.ratio_bounds.1]
  have e : l.rate * l.ratio = 3/2 := div_mul_cancel₀ _ p.ne'
  have r := mul_nonneg F.pos.ht.le p.le
  rw [F.ratio]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right a.1 r,
    mul_le_mul_of_nonneg_right a.2 r, mul_le_mul_of_nonneg_left l.ratio_bounds.2 F.pos.ht.le,
    congrArg (fun z => z * (i : ℝ) * F.pos.t) e]

end Layer

end SquarePacking.WastedSpace.ThreeAngles
