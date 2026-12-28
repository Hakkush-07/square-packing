module

public import SquarePacking.WastedSpace.BelowInteger.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strips along a boundary of bounded slope variation

Use whole rows for each panel, with a straight wall below the true width.
The lost area at bends is bounded by the total variation of the slope.
There is no need to end a panel exactly at a bend.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace.BelowInteger

open Staircase

variable {a : ℝ} {w : ℝ → ℝ} {i j : ℕ}

private theorem panel (large : 2 ^ 34 ≤ a) (cont : Continuous w)
    (wide : 2 * a ^ 2 ≤ w i) (le : i ≤ j) (short : (j : ℝ) - i ≤ a ^ 3)
    {p v : ℝ} (lo : 1 ≤ a ^ 2 * p) (hi : a ^ 2 * p ≤ 2) (pos : 0 ≤ v)
    (bounds : ∀ y ∈ Icc (i : ℝ) j, w i + p * (y - i) ≤ w y ∧
      w y ≤ w i + (p + v) * (y - i)) :
    Fits univ {z : Point | 0 < z.1 ∧ z.1 < w z.2 ∧ (i : ℝ) < z.2 ∧ z.2 < j}
      ((∫ y in (i : ℝ)..j, w y) - (114 * a ^ 2 + a ^ 6 / 2 * v)) := by
  have ij : (i : ℝ) ≤ j := by exact_mod_cast le
  have h : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := Nat.cast_sub le
  have tile := strip large lo hi wide (j - i) (h.trans_le short)
  rw [h] at tile
  refine (Fits.move tile 0 i ?_).lower ?_
  · rintro z ⟨l,r,b,t⟩
    have zlo := (bounds ((i : ℝ) + z.2) ⟨by linarith, by linarith⟩).1
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have int : IntervalIntegrable (fun y : ℝ => (p + v) * (y - i)) volume i j :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable ..
  have area := intervalIntegral.integral_mono_on ij (cont.intervalIntegrable _ _)
    (intervalIntegrable_const.add int) (fun y hy => (bounds y hy).2)
  rw [intervalIntegral.integral_add intervalIntegrable_const int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((show Continuous (fun y : ℝ => y) from continuous_id).intervalIntegrable ..)
      intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul] at area
  linarith only [area,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr ij) short 2) pos]

/-- The loss for a width with slopes between a⁻² and 2a⁻². On each short
interval the increase of V must dominate the range of the slopes there. -/
theorem panels (large : 2 ^ 34 ≤ a) (N : ℕ) (w : ℝ → ℝ) (cont : Continuous w)
    (V : ℕ → ℝ) (wide : ∀ i : ℕ, i ≤ N → 2 * a ^ 2 ≤ w i)
    (bounds : ∀ i j : ℕ, i ≤ j → j ≤ N → (j : ℝ) - i ≤ a ^ 3 →
      ∃ p, 1 ≤ a ^ 2 * p ∧ a ^ 2 * p ≤ 2 ∧ V i ≤ V j ∧
        ∀ y ∈ Icc (i : ℝ) j, w i + p * (y - i) ≤ w y ∧
          w y ≤ w i + (p + (V j - V i)) * (y - i)) :
    Fits univ {z : Point | 0 < z.1 ∧ z.1 < w z.2 ∧ 0 < z.2 ∧ z.2 < N}
      ((∫ y in (0 : ℝ)..N, w y) - (114 * a ^ 2 + 228 * N / a + a ^ 6 / 2 * (V N - V 0))) := by
  have pa : 0 < a := by linarith
  have big : 2 ≤ a ^ 3 := by
    linarith only [pow_le_pow_left₀ (by norm_num) large 3]
  suffices fit : ∀ j : ℕ, j ≤ N →
      Fits univ {z : Point | 0 < z.1 ∧ z.1 < w z.2 ∧ 0 < z.2 ∧ z.2 < j}
        ((∫ y in (0 : ℝ)..j, w y) - (114 * a ^ 2 + 228 * j / a + a ^ 6 / 2 * (V j - V 0)))
    from fit N le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro jN
    have slice (i : ℕ) (ij : i ≤ j) (short : (j : ℝ) - i ≤ a ^ 3) :
        Fits univ {z : Point | 0 < z.1 ∧ z.1 < w z.2 ∧ (i : ℝ) < z.2 ∧ z.2 < j}
          ((∫ y in (i : ℝ)..j, w y) - (114 * a ^ 2 + a ^ 6 / 2 * (V j - V i))) := by
      obtain ⟨p,lo,hi,v,bd⟩ := bounds i j ij jN short
      exact panel large cont (wide i (ij.trans jN)) ij short lo hi (sub_nonneg.mpr v) bd
    by_cases small : (j : ℝ) ≤ a ^ 3
    · have base := slice 0 (Nat.zero_le _) (by simpa using small)
      simp only [Nat.cast_zero] at base
      exact base.lower (by linarith only [show 0 ≤ 228 * (j : ℝ) / a by positivity])
    let i := j - ⌊a ^ 3⌋₊
    have lt : ⌊a ^ 3⌋₊ < j := by
      exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ a ^ 3)).trans_lt (lt_of_not_ge small)
    have eq : (i : ℝ) = (j : ℝ) - ⌊a ^ 3⌋₊ := Nat.cast_sub lt.le
    have size : a ^ 3 / 2 ≤ (j : ℝ) - i := by
      linarith only [eq,big,Nat.lt_floor_add_one (a ^ 3)]
    have ij : i < j := by exact_mod_cast (show (i : ℝ) < j by linarith)
    have left := ih i ij (ij.le.trans jN)
    have right := slice i ij.le (by linarith only [eq,Nat.floor_le (by positivity : 0 ≤ a ^ 3)])
    refine (Fits.add left right ?_ ?_ ?_).lower ?_
    · rintro z ⟨l,r,b,t⟩
      exact ⟨l,r,b,t.trans (by exact_mod_cast ij)⟩
    · rintro z ⟨l,r,b,t⟩
      exact ⟨l,r,(Nat.cast_nonneg _).trans_lt b,t⟩
    · exact fun _ x y => x.2.2.2.not_ge y.2.2.1.le
    have pay : 114 * a ^ 2 ≤ 228 * (j : ℝ) / a - 228 * i / a := by
      rw [← sub_div, le_div_iff₀ pa]
      linarith only [size]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable 0 i) (cont.intervalIntegrable i j)]
    linarith only [pay]

end SquarePacking.WastedSpace.BelowInteger
