module

public import SquarePacking.Finite.FineGrid

/-! # The density envelope along a wall of the fine field -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SquarePacking.Finite.FineGrid

/-- Convert the tangential weights of a wall into a density on the real line.
The envelope is zero beyond the two ends of the board. -/
def wallProfile (weight : ℕ → ℕ → ℕ) (L : ℝ) : ℝ → ℝ≥0∞ :=
  (Icc 0 L).indicator fun s => ENNReal.ofReal
    ((weight ⌊16 * s⌋₊ ⌊16 * (L - s)⌋₊ : ℝ) / scale)

theorem diagonal_lt_window : √2 < (23 / 16 : ℝ) := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem wall_indices {L x : ℝ} (hL : 16 ≤ L) (hx : x ∈ Icc 0 L)
    (near : min x (L - x) ≤ √2) :
    min ⌊16 * x⌋₊ ⌊16 * (L - x)⌋₊ < 23 ∧ 140 ≤ max ⌊16 * x⌋₊ ⌊16 * (L - x)⌋₊ := by
  have indices {u v : ℝ} (hu : 0 ≤ u) (hd : u ≤ √2) (sum : u + v = L) :
      ⌊16 * u⌋₊ < 23 ∧ 140 ≤ ⌊16 * v⌋₊ := by
    constructor
    · apply (Nat.floor_lt (by positivity)).2
      norm_num
      linarith [diagonal_lt_window]
    · apply Nat.le_floor
      norm_num
      linarith [diagonal_lt_window]
  rcases min_le_iff.mp near with h | h
  · obtain ⟨lo, hi⟩ := indices (v := L - x) hx.1 h (by ring)
    exact ⟨(min_le_left ..).trans_lt lo, hi.trans (le_max_right ..)⟩
  · obtain ⟨lo, hi⟩ := indices (v := x) (sub_nonneg.mpr hx.2) h (by ring)
    exact ⟨(min_le_right ..).trans_lt lo, hi.trans (le_max_left ..)⟩

theorem value_le_xWall {L : ℝ} (hL : 16 ≤ L) {p : Point} (near : min p.1 (L - p.1) ≤ √2) :
    value L L p ≤ wallProfile xWallWeight L p.2 := by
  by_cases hp : p ∈ rect L L
  · obtain ⟨lo, hi⟩ := wall_indices hL hp.1 near
    rw [value, indicator_of_mem hp, wallProfile, indicator_of_mem hp.2]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (cellWeight_le_xWallWeight lo hi)) (Nat.cast_nonneg _))
  · rw [value_of_notMem hp]
    exact zero_le

theorem value_le_yWall {L : ℝ} (hL : 16 ≤ L) {p : Point} (near : min p.2 (L - p.2) ≤ √2) :
    value L L p ≤ wallProfile yWallWeight L p.1 := by
  by_cases hp : p ∈ rect L L
  · obtain ⟨lo, hi⟩ := wall_indices hL hp.2 near
    rw [value, indicator_of_mem hp, wallProfile, indicator_of_mem hp.1]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (cellWeight_le_yWallWeight lo hi)) (Nat.cast_nonneg _))
  · rw [value_of_notMem hp]
    exact zero_le

end SquarePacking.Finite.FineGrid
