module

public import SquarePacking.WastedSpace.FourAngles.Rounding
public import SquarePacking.WastedSpace.FourAngles.Metrics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A common estimate for the two rounded indices -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

/-- Both (i, omitted i) and (first j, j) lie in this strip. The ceiling
may move a point by one row, and a row by at most two slots. -/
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

def ratio := 1 + (direction l.left - l.u) * f.p

theorem ratio_bounds : l.ratio ∈ Icc 0 2 := by
  have a := mul_le_mul_of_nonneg_right l.hi f.pnn
  have b := mul_nonneg l.lo f.pnn
  unfold ratio direction
  rcases side_cases l.left with e | e <;> rw [e] <;> constructor <;>
    linarith only [a,b,f.pnn,f.psmall]

theorem rate_eq (i : ℕ) :
    f.t * f.m = 1 → f.t * (l.rate * i) = ((i : ℝ) / l.b) * (1 + l.u * f.p) := by
  intro tm
  unfold rate
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_mul_eq_mul_div]
  congr 1
  linear_combination (1 + l.u * f.p) * i * tm

namespace Scheduled

variable {l} {W δ : ℝ} (h : l.Scheduled W δ)
include h

theorem ratio_height :
    f.t * l.b - l.ratio * (1 + l.u * f.p) ∈ Icc (-6 * f.t) (9 * f.t) := by
  have u : (direction l.left - l.u) * l.u ∈ Icc (-1 : ℝ) 1 := by
    unfold direction
    rcases side_cases l.left with e | e <;> rw [e] <;> constructor <;>
      nlinarith [l.lo,l.hi]
  have a := mul_le_mul_of_nonneg_right u.1 (sq_nonneg f.p)
  have b := mul_le_mul_of_nonneg_right u.2 (sq_nonneg f.p)
  unfold ratio
  constructor <;> linarith only [a,b,h.height.1,h.height.2,p_sq f]

theorem balance {i n : ℕ} (hi : i ≤ l.b) (a : l.Aligned i n) :
    f.t * i - l.ratio * (f.t * n) ∈ Icc (-6 * f.t) (15 * f.t) := by
  let x := (i : ℝ) / l.b
  have xp : 0 ≤ x := div_nonneg (Nat.cast_nonneg i) l.bp.le
  have xu : x ≤ 1 := (div_le_iff₀ l.bp).mpr (by rw [one_mul]; exact_mod_cast hi)
  have eq : x * l.b = i := div_mul_cancel₀ _ l.bp.ne'
  have exact_rate : f.t * (l.rate * i) = x * (1 + l.u * f.p) := l.rate_eq i h.exact_size
  have low := mul_le_mul_of_nonneg_left h.ratio_height.1 xp
  have high := mul_le_mul_of_nonneg_left h.ratio_height.2 xp
  have cap := mul_le_of_le_one_left f.ht.le xu
  have r := mul_nonneg l.ratio_bounds.1 f.ht.le
  have ru := mul_le_mul_of_nonneg_right l.ratio_bounds.2 f.ht.le
  constructor <;> linarith only [low,high,cap,ru,
    mul_le_mul_of_nonneg_left a.1 r, mul_le_mul_of_nonneg_left a.2 r,
    congrArg (fun z => f.t * z) eq, congrArg (fun z => l.ratio * z) exact_rate]

end Scheduled

end Layer

end SquarePacking.WastedSpace.FourAngles
