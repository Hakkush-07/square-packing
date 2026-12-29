module

public import SquarePacking.Deficiency.StripCover.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Triangular weights on a moving unit mesh

Each integer translate of a cut selects one row in every column.
The full weights sum to one at every cut. The smaller weights at row
centers stay below these full weights even after a half-unit shift.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered

/-- The mesh uses N consecutive unit intervals. -/
structure Window (N : ℕ) where
  weight : ℝ → ℝ
  rate : ℝ
  nn : 0 ≤ rate
  positive : ∀ y, 0 ≤ weight y
  lip : ∀ y z, |weight y - weight z| ≤ rate * |y - z|
  left : weight 0 = 0
  right : weight N = 0
  mass : ∀ z ∈ Ico (0 : ℝ) 1, ∑ j ∈ Finset.range N, weight (z + j) = 1

/-- One explicit choice with Lipschitz constant h⁻². -/
def tent (h : ℕ) (ph : 0 < h) : Window (h + h) where
  weight y := max 0 (h - |y - h|) / (h : ℝ) ^ 2
  rate := 1 / (h : ℝ) ^ 2
  nn := by positivity
  positive _ := by positivity
  lip y z := by
    rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (h : ℝ)), div_mul_eq_mul_div, one_mul]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have b := abs_abs_sub_abs_le_abs_sub (y - h) (z - h)
    rw [sub_sub_sub_cancel_right] at b
    obtain ⟨l, u⟩ := abs_le.mp b
    rw [abs_le]
    grind
  left := by simp
  right := by simp
  mass z hz := by
    have hp : (0 : ℝ) < h := by exact_mod_cast ph
    rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
    have pair (i : ℕ) (hi : i ∈ Finset.range h) :
        max 0 (h - |z + i - h|) / (h : ℝ) ^ 2 +
          max 0 (h - |z + ((h + i : ℕ) : ℝ) - h|) / (h : ℝ) ^ 2 = 1 / h := by
      have b : (i : ℝ) + 1 ≤ h := by exact_mod_cast Finset.mem_range.mp hi
      have l : 0 ≤ z + i := add_nonneg hz.1 (Nat.cast_nonneg _)
      have u : z + i ≤ h := by linarith [hz.2]
      rw [Nat.cast_add, abs_of_nonpos (by linarith : z + i - h ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ z + (h + (i : ℝ)) - h),
        max_eq_right (by linarith), max_eq_right (by linarith)]
      field_simp
      ring
    rw [Finset.sum_congr rfl pair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp

variable {N : ℕ}

namespace Window

variable (W : Window N)

def lower (y : ℝ) := max 0 (W.weight y - W.rate / 2)

theorem lower_nn (y : ℝ) : 0 ≤ W.lower y := le_max_left ..

theorem lower_le {y z : ℝ} (h : |y - z| ≤ 1 / 2) : W.lower y ≤ W.weight z := by
  have b := (W.lip y z).trans (mul_le_mul_of_nonneg_left h W.nn)
  exact max_le (W.positive _) (by linarith [(abs_le.mp b).2])

theorem lower_lip (y z : ℝ) : |W.lower y - W.lower z| ≤ W.rate * |y - z| := by
  obtain ⟨l, u⟩ := abs_le.mp (W.lip y z)
  unfold lower
  rw [abs_le]
  grind

/-- Integer numbering of the row that meets a given label. -/
def index (φ z : ℝ) (j : ℕ) := if Int.fract z ≤ φ then j else j + 1

def center (φ : ℝ) (j : ℕ) := φ + j - 1 / 2

def label (z : ℝ) (j : ℕ) := Int.fract z + j

theorem center_index {φ : ℝ} (hp : φ ∈ Ico (0 : ℝ) 1) (z : ℝ) (j : ℕ) :
    center φ (index φ z j) = label z j + saw z φ := by
  obtain ⟨lo, hi⟩ := hp
  have l := Int.fract_nonneg z
  have u := Int.fract_lt_one z
  unfold center index label saw
  rw [← Int.fract_sub_fract]
  split
  · rw [Int.fract_eq_self.mpr (show φ - Int.fract z ∈ Ico (0 : ℝ) 1 from
      ⟨by linarith, by linarith⟩)]
    ring
  rw [← Int.fract_add_one (φ - Int.fract z),
    Int.fract_eq_self.mpr (show φ - Int.fract z + 1 ∈ Ico (0 : ℝ) 1 from
    ⟨by linarith, by linarith⟩)]
  push_cast
  ring

/-- Both possible index shifts give the very same weighted sum. -/
theorem shift_sum {φ : ℝ} (hp : φ ∈ Ico (0 : ℝ) 1) (z : ℝ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, W.lower (center φ (index φ z j)) * f (index φ z j)) =
      ∑ j ∈ Finset.range N, W.lower (center φ j) * f j := by
  by_cases h : Int.fract z ≤ φ
  · simp [index, h]
  have zero : W.lower (center φ 0) = 0 := le_antisymm
    ((W.lower_le (z := 0) (by
      simp only [center, Nat.cast_zero, add_zero, sub_zero]
      rw [abs_le]; constructor <;> linarith [hp.1, hp.2])).trans_eq W.left) (W.lower_nn _)
  have last : W.lower (center φ N) = 0 := le_antisymm
    ((W.lower_le (z := N) (by
      unfold center; rw [abs_le]; constructor <;> linarith [hp.1, hp.2])).trans_eq W.right)
    (W.lower_nn _)
  have b := Finset.sum_range_sub (fun j => W.lower (center φ j) * f j) N
  rw [Finset.sum_sub_distrib, zero, last, zero_mul, zero_mul, sub_zero] at b
  simp only [index, ite_eq_right h]
  exact sub_eq_zero.mp b

end Window

end SquarePacking.Deficiency.StripCover
