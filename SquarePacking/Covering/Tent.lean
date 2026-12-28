module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # An exact sum for trapezoidal chords

A projected chord is the overlap of two intervals. Writing it as a second
difference of the positive part gives a finite sum with a periodic error.
-/

@[expose] public section
noncomputable section
open Finset

namespace SquarePacking.Covering

def tent (a b x : ℝ) := max (min a x - max 0 (x - b)) 0

private def rem (x : ℝ) := Int.fract x * (1 - Int.fract x) / 2

private theorem rem_le {x y : ℝ} (h : x ≤ y) : |rem y - rem x| ≤ (y - x) / 2 := by
  have fx := Int.fract_nonneg x
  have fy := Int.fract_nonneg y
  have gx := Int.fract_lt_one x
  have gy := Int.fract_lt_one y
  have ex := Int.fract_add_floor x
  have ey := Int.fract_add_floor y
  unfold rem
  rcases (Int.floor_mono h).eq_or_lt with eq | lt
  · rw [eq] at ex
    have he : Int.fract y - Int.fract x = y - x := by linarith
    have le : Int.fract x ≤ Int.fract y := by linarith
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr le) (show
      0 ≤ 2 - Int.fract x - Int.fract y by linarith)]
  · have gap : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast (Int.add_one_le_iff.mpr lt)
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg fx (sub_nonneg.mpr gx.le),
      mul_nonneg fy (sub_nonneg.mpr gy.le), sq_nonneg (1 - Int.fract x)]

private theorem rem_shift (x a : ℝ) (z : ℤ) :
    |rem x - rem (x - a)| ≤ |a - z| / 2 := by
  have per : rem (x - a + z) = rem (x - a) := by simp [rem]
  rw [← per]
  rcases le_total (x - a + z) x with le | le
  · exact (rem_le le).trans (by linarith [le_abs_self (a - (z : ℝ))])
  · rw [abs_sub_comm]
    exact (rem_le le).trans (by linarith [neg_le_abs (a - (z : ℝ))])

private theorem ramps (n : ℕ) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ n + 1) :
    ∑ i ∈ range n, max (x - ((i : ℝ) + 1)) 0 = x * (x - 1) / 2 + rem x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at hi
    rcases hi.eq_or_lt with rfl | lt
    · simp [rem]
    · rw [sum_range_zero, rem, Int.fract_eq_self.mpr ⟨lo, lt⟩]
      ring
  | succ n ih =>
    by_cases h : x ≤ 1
    · rw [sum_range_succ, ih lo (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n]), add_zero]
    · push_cast at hi
      rw [sum_range_succ', Nat.cast_zero, zero_add, max_eq_left (by linarith)]
      have shift (i : ℕ) : x - (↑(i + 1 : ℕ) + 1) = x - 1 - ((i : ℝ) + 1) := by
        push_cast
        ring
      simp_rw [shift]
      rw [ih (by linarith) (by linarith)]
      unfold rem
      rw [Int.fract_sub_one]
      ring

private theorem tent_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    tent a b x = max x 0 - max (x - a) 0 - max (x - b) 0 + max (x - a - b) 0 := by
  unfold tent
  grind

/-- The discrepancy is bounded by the distance of either projected length
to any integer. No limiting or generic-position assumption is needed. -/
theorem tent_sum (n : ℕ) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : a + b ≤ t) (hi : t ≤ n + 1) (z : ℤ) :
    |(∑ i ∈ range n, tent a b (t - ((i : ℝ) + 1))) - a * b| ≤ |a - z| := by
  have eq (i : ℕ) :
      tent a b (t - ((i : ℝ) + 1)) =
        max (t - (i + 1)) 0 - max (t - a - (i + 1)) 0 -
          max (t - b - (i + 1)) 0 + max (t - a - b - (i + 1)) 0 := by
    rw [tent_eq ha hb, sub_right_comm t _ a, sub_right_comm t _ b,
      sub_right_comm (t - a) _ b]
  simp_rw [eq]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ramps n (by linarith) hi,
    ramps n (x := t - a) (by linarith) (by linarith),
    ramps n (x := t - b) (by linarith) (by linarith),
    ramps n (x := t - a - b) (by linarith) (by linarith)]
  have l := abs_le.mp (rem_shift t a z)
  have r := abs_le.mp (rem_shift (t - b) a z)
  rw [sub_right_comm t b a] at r
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SquarePacking.Covering
