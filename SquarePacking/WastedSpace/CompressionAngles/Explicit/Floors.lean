module

public import SquarePacking.WastedSpace.CompressionAngles.Columns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A floor sum for the narrowing side rows -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles.Explicit

open Staircase Set

/-- A periodic quadratic controls the accumulated rounding error. -/
private def credit (x : ℝ) := Int.fract x * (1 - Int.fract x) / 2

private theorem step (x g : ℝ) (hg : 0 < g) :
    g * (x - (⌊x⌋₊ : ℝ)) ≤ g / 2 + g ^ 2 / 2 + credit (x - g) - credit x := by
  have hf : x - (⌊x⌋₊ : ℝ) ≤ Int.fract x := by
    rw [Int.fract, ← Int.floor_toNat]
    gcongr
    exact_mod_cast Int.self_le_toNat _
  apply (mul_le_mul_of_nonneg_left hf hg.le).trans
  unfold credit
  by_cases h : g ≤ Int.fract x
  · have eq : Int.fract (x - g) = Int.fract x - g := by
      rw [show x - g = Int.fract x - g + ⌊x⌋ by unfold Int.fract; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith,
          by linarith [Int.fract_lt_one x]⟩]
    rw [eq]
    linarith
  · linarith only [mul_nonneg (Int.fract_nonneg (x-g))
      (sub_nonneg.mpr (Int.fract_lt_one (x-g)).le),
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
        (show 0 ≤ 1 - (Int.fract x - g) by linarith)]

theorem floors (x g : ℝ) (hg : 0 < g) (m : ℕ) :
    x * m + g * m ^ 2 / 2 - m / 2 - g * m - 1 / (8 * g) ≤
      ∑ i ∈ Finset.range m, (⌊x + g * i⌋₊ : ℝ) := by
  have aux (n : ℕ) :
      g * (x * n + g * n ^ 2 / 2 - n / 2 - g * n -
        ∑ i ∈ Finset.range n, (⌊x + g * i⌋₊ : ℝ)) ≤
        credit (x - g) - credit (x + g * n - g) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ,
        show x + g * (n + 1 : ℝ) - g = x + g * n by ring]
      linarith only [ih, step (x + g * n) g hg]
  apply le_of_mul_le_mul_left _ hg
  have e : g * (1 / (8 * g)) = 1 / 8 := by field_simp
  have low : 0 ≤ credit (x + g * m - g) :=
    div_nonneg (mul_nonneg (Int.fract_nonneg _)
      (sub_nonneg.mpr (Int.fract_lt_one _).le)) (by norm_num)
  have high : credit (x - g) ≤ 1 / 8 := by
    unfold credit
    nlinarith [sq_nonneg (Int.fract (x - g) - 1 / 2)]
  linarith only [aux m, e, low, high]

end SquarePacking.WastedSpace.CompressionAngles.Explicit
