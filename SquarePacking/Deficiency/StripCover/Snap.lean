module

public import SquarePacking.Deficiency.StripCover.Scan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Snapping and common labels

Start with the entry phases and a preliminary travel. They can be
chosen before taking any column means. Snap an exit close to the next
entry, leaving both entries fixed. The exterior travel at index zero
only sets the labels and has zero tilt.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered Window

/-- A positive error is needed for the strict interior test on faces. -/
structure Step (x ε : ℝ) where
  adjust : ℝ
  trim : ℝ
  close : |adjust| ≤ 6 * ε
  pos : 0 < trim
  room : ε + |adjust| ≤ trim
  cost : trim ≤ 7 * ε
  width : let p := Int.fract (x + adjust)
          6 * trim ≤ 1 - p ∧ (p = 0 ∨ 6 * trim ≤ p)

def snap (x ε : ℝ) (pe : 0 < ε) (tiny : 42 * ε ≤ 1) : Step x ε := by
  let p := Int.fract x
  have lo : 0 ≤ p := Int.fract_nonneg _
  have hi : p < 1 := Int.fract_lt_one _
  by_cases left : p < 6 * ε
  · have eq : Int.fract (x + -p) = 0 := by
      rw [show x + -p = (⌊x⌋ : ℝ) by unfold p Int.fract; ring, Int.fract_intCast]
    refine ⟨-p, 7 * ε, by rw [abs_neg, abs_of_nonneg lo]; linarith, by positivity,
      by rw [abs_neg, abs_of_nonneg lo]; linarith, le_rfl, ?_⟩
    simp only [eq]
    exact ⟨by linarith, Or.inl trivial⟩
  by_cases right : 1 - p < 6 * ε
  · have eq : Int.fract (x + (1 - p)) = 0 := by
      rw [show x + (1 - p) = (⌊x⌋ : ℝ) + 1 by unfold p Int.fract; ring,
        Int.fract_add_one, Int.fract_intCast]
    have nn := sub_nonneg.mpr hi.le
    refine ⟨1 - p, 7 * ε, by rw [abs_of_nonneg nn]; linarith, by positivity,
      by rw [abs_of_nonneg nn]; linarith, le_rfl, ?_⟩
    simp only [eq]
    exact ⟨by linarith, Or.inl trivial⟩
  refine ⟨0, ε, by rw [abs_zero]; positivity, pe, by simp, by linarith, ?_⟩
  simp only [add_zero]
  exact ⟨le_of_not_gt right, Or.inr (le_of_not_gt left)⟩

/-- The starting label Y is a physical height. All further translations
are computed from the preliminary travels and the snapping corrections. -/
structure Route where
  Y : ℝ
  v : ℕ → ℝ
  b : ℕ → ℝ
  ε : ℕ → ℝ
  pos : ∀ i, 0 < ε i
  tiny : ∀ i, 42 * ε i ≤ 1

namespace Route

variable (F : Route)

def step (i : ℕ) := snap (F.v i + F.b i - F.v (i + 1)) (F.ε i) (F.pos i) (F.tiny i)

def travel (i : ℕ) := F.b i + (F.step i).adjust

def base (i : ℕ) := F.Y + ∑ j ∈ Finset.range i, F.travel j

def phase (i : ℕ) := Int.fract (F.v i - F.base i)

theorem base_succ (i : ℕ) : F.base (i + 1) = F.base i + F.travel i := by
  rw [base, base, Finset.sum_range_succ, add_assoc]

theorem distance (i : ℕ) :
    |F.base i - F.Y| ≤ ∑ j ∈ Finset.range i, (|F.b j| + 6 * F.ε j) := by
  rw [base, add_sub_cancel_left]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
    (abs_add_le _ _).trans (add_le_add le_rfl (F.step j).close))

theorem shift (i : ℕ) :
    Int.fract (F.phase i - F.phase (i + 1)) =
      Int.fract (F.v i + F.travel i - F.v (i + 1)) := by
  rw [phase, phase, Int.fract_fract_sub, Int.fract_sub_fract, base_succ]
  congr 1
  ring

theorem width (i : ℕ) :
    let p := Int.fract (F.phase i - F.phase (i + 1))
    6 * (F.step i).trim ≤ 1 - p ∧ (p = 0 ∨ 6 * (F.step i).trim ≤ p) := by
  rw [shift, travel, show F.v i + (F.b i + (F.step i).adjust) - F.v (i + 1) =
    F.v i + F.b i - F.v (i + 1) + (F.step i).adjust by ring]
  exact (F.step i).width

theorem nominal (i j : ℕ) :
    F.base i + center (F.phase i) j =
      F.v i + ((j : ℝ) - ⌊F.v i - F.base i⌋) - 1 / 2 := by
  unfold Window.center phase Int.fract
  ring

end Route

end SquarePacking.Deficiency.StripCover
