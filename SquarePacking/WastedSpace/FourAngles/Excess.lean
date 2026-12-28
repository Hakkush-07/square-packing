module

public import SquarePacking.WastedSpace.FourAngles.Alignment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Accumulated error in the height of a stack -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

theorem factor_mul : factor l.left l.u * f.p ∈ Icc 0 (3 * f.p) := by
  have h := factor_bounds (left := l.left) l.lo l.hi
  exact ⟨mul_nonneg (zero_le_one.trans h.1) f.pnn, mul_le_mul_of_nonneg_right h.2 f.pnn⟩

theorem compensated_ratio :
    (1 + direction l.left * f.p) * l.ratio ≤
      1 + direction l.left * factor l.left l.u * f.p + 4 * f.t := by
  have a := mul_le_mul_of_nonneg_right l.hi (sq_nonneg f.p)
  have b := mul_nonneg l.lo (sq_nonneg f.p)
  unfold ratio factor direction
  rcases side_cases l.left with e | e <;> rw [e] <;> linarith only [a,b,p_sq f,f.ht]

namespace Scheduled

variable {l} {W δ : ℝ} (h : l.Scheduled W δ)
include h

theorem scaled {i : ℕ} (hi : i ≤ l.b) : f.t * i ≤ 2 := by
  have e : (i : ℝ) ≤ l.b := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_left e f.ht.le, h.close.2, f.psmall]

theorem pitch_sum {i : ℕ} (hi : i ≤ l.b) :
    (i : ℝ) * (l.pitch - 1) ≤
      (1 - side l.left * f.p) * (f.t * i) + 24 * f.t := by
  linarith only [mul_le_mul_of_nonneg_left l.pitch_upper (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_left (h.scaled hi) f.ht.le]

/-- On the right, retain the gain p·ti from the sloping part of the stack.
This leaves exactly the same coefficient for both sides of a pair. -/
theorem excess {i n : ℕ} (hi : i ≤ l.b) (hn : n ≤ f.m) (a : l.Aligned i n) :
    (i : ℝ) * (l.pitch - 1) + (1 - side l.left) * f.p * (f.t * i) ≤
      (1 + direction l.left * factor l.left l.u * f.p) * (f.t * n) + 58 * f.t := by
  have s : 1 + direction l.left * f.p ∈ Icc 0 2 := by
    unfold direction
    rcases side_cases l.left with e | e <;> rw [e] <;> constructor <;>
      linarith [f.psmall, f.pnn]
  have t : f.t * n ≤ 1 := by
    rw [← h.exact_size]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) f.ht.le
  have n₀ := mul_nonneg f.ht.le (Nat.cast_nonneg (α := ℝ) n)
  have r := mul_le_mul_of_nonneg_left (h.balance hi a).2 s.1
  have c := mul_le_mul_of_nonneg_right l.compensated_ratio n₀
  have adj : 1 - side l.left * f.p + (1 - side l.left) * f.p =
      1 + direction l.left * f.p := by unfold direction; ring
  linarith only [h.pitch_sum hi, r, c,
    congrArg (fun z => z * (f.t * i)) adj,
    mul_le_mul_of_nonneg_right s.2 f.ht.le,
    mul_le_mul_of_nonneg_left t f.ht.le]

end Scheduled

end Layer

end SquarePacking.WastedSpace.FourAngles
