module

public import SquarePacking.WastedSpace.CompressionAngles.Rows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting tiles in both parts of the end staircase -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

namespace End

variable (e : End)

/-- Count occupied row slots by column instead of by row. -/
theorem count_active :
    ∑ j ∈ Finset.range e.W, ((e.active j).card : ℝ) =
      ∑ i ∈ Finset.range e.I, ((e.W : ℝ) - e.J i) := by
  have eq (j : ℕ) : ((e.active j).card : ℝ) =
      ∑ i ∈ Finset.range e.I, if e.J i ≤ j then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [active]
  simp_rw [eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have sets : (Finset.range e.W).filter (fun j => e.J i ≤ j) =
      Finset.range e.W \ Finset.range (e.J i) := by
    ext j
    simp
  rw [← Finset.sum_filter, sets, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_sdiff_of_subset (Finset.range_mono (e.low i (Finset.mem_range.mp hi)))]
  simp only [Finset.card_range, Nat.cast_sub (e.low i (Finset.mem_range.mp hi))]

private theorem left_sum (n : ℕ) (a t d : ℝ) :
    ∑ i ∈ Finset.range n, (a + t * (i * d)) * d =
      n * d * a + t * (n * d) * (n * d - d) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Tile gain from the columns relative to the slots reserved in the
base rectangle. This estimate works for either treatment of the walls. -/
theorem column_budget
    (close : ∀ i < e.I, e.w + e.f.t * (i * e.d) ≤
      (e.J i : ℝ) + (e.m - (e.J i : ℝ)) * e.c + e.s + (1 - e.c)) :
    let u := e.I * e.d
    e.f.area e.w e.h - (u * (e.s + (1 - e.c)) + e.f.t * u * e.d / 2 +
        (e.h - u) * (e.w - e.W + e.f.t * e.h)) ≤
      (∑ i ∈ Finset.range e.I, ((e.m : ℝ) - e.J i)) + e.W * e.h -
        (∑ j ∈ Finset.range e.W, ((e.active j).card : ℝ)) * e.d := by
  intro u
  have each (i : ℕ) (hi : i ∈ Finset.range e.I) :
      (e.w - e.W - (e.s + (1 - e.c)) + e.f.t * (i * e.d)) * e.d ≤
      ((e.m : ℝ) - e.J i) - ((e.W : ℝ) - e.J i) * e.d := by
    have g := mul_le_mul_of_nonneg_right (close i (Finset.mem_range.mp hi)) e.dp.le
    have h := congrArg (fun x : ℝ => ((e.m : ℝ) - e.J i) * x) e.cd
    linarith only [g, h]
  have h := Finset.sum_le_sum each
  rw [left_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← e.count_active] at h
  unfold u Frame.area
  linarith only [h, mul_nonneg e.f.ht.le (sq_nonneg (e.h - e.I * e.d))]

/-- Sharp accounting up to the cost of the two upright intervals per row.
The last two terms charge the slope and the unrepresented part of the base. -/
theorem cost {A : Set ℝ} (zero : 0 ∈ A) (ang : e.α ∈ A)
    (close : ∀ i < e.I, e.w + e.f.t * (i * e.d) ≤
      (e.J i : ℝ) + (e.m - (e.J i : ℝ)) * e.c + e.s + (1 - e.c)) :
    let u := e.I * e.d
    Fits A (e.f.trapezoid e.w e.h) (e.f.area e.w e.h -
      (e.W * (e.p + 2) + u * (e.s + (1 - e.c)) + e.f.t * u * e.d / 2 +
        (e.h - u) * (e.w - e.W + e.f.t * e.h))) := by
  intro u
  apply (e.pack zero ang).lower
  have rows :
      (∑ j ∈ Finset.range e.W, (e.h - (e.active j).card * e.d - e.p - 2)) =
       (e.W : ℝ) * (e.h - e.p - 2) -
       (∑ j ∈ Finset.range e.W, ((e.active j).card : ℝ)) * e.d := by
    rw [Finset.sum_mul, ← Finset.card_range e.W, ← nsmul_eq_mul,
      ← Finset.sum_const]
    simp only [Finset.card_range]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [rows]
  unfold u
  linarith only [e.column_budget close]

end End

end SquarePacking.WastedSpace.CompressionAngles
