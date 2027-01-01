module

public import SquarePacking.Deficiency.Rectangle.Directional
public import SquarePacking.Deficiency.Rectangle.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp rectangle deficiency, uniformly in both sides

The lower coefficient holds for all positive widths. The single-band
construction supplies the matching upper bound from the band width on.
For the either-side convention one threshold on the shorter side suffices.
-/

public section

open Filter

namespace SquarePacking.Deficiency.Rectangle

/-- The full directional asymptotic starts at the width of a single band. -/
theorem horizontal_uniform (band : HosonoBand) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, Band.width k ≤ n →
      |(horizontalDeficiency n k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ) - kappa| < ε := by
  filter_upwards [horizontal_lower (sub_lt_self kappa he), horizontal_ratio_upper band he,
    Band.width_range, eventually_gt_atTop 0] with k lower upper range hk
  intro n le
  have hn : 0 < n := lt_trans (by decide) (range.1.trans_le le)
  have lo := (lt_div_iff₀ (by positivity)).mpr (lower n hn)
  exact abs_lt.mpr ⟨by linarith only [lo], by linarith only [upper n le]⟩

/-- Both the first successful count and the last unsuccessful count have
the same leading term. The threshold is chosen before either side. -/
theorem rectangle_uniform (band : HosonoBand) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ {a b : ℕ}, K ≤ min a b →
      let m := min a b
      |(rectangleDeficiency a b : ℝ) / (m : ℝ) ^ (3 / 8 : ℝ) - kappa| < ε ∧
      |(cStarRect a b : ℝ) / (m : ℝ) ^ (3 / 8 : ℝ) - kappa| < ε := by
  obtain ⟨L, lower⟩ := cStarRect_lower (sub_lt_self kappa he)
  obtain ⟨J, upper⟩ := eventually_atTop.mp
    ((horizontal_ratio_upper band he).and Band.width_range)
  refine ⟨max 1 (max L J), ?_⟩
  intro a b large m
  obtain ⟨pos, rest⟩ := max_le_iff.mp large
  obtain ⟨ha, hb⟩ := le_min_iff.mp pos
  obtain ⟨lo, hi⟩ := max_le_iff.mp rest
  have pm : 0 < m := pos
  have pw : 0 < (m : ℝ) ^ (3 / 8 : ℝ) := by positivity
  have left := (lt_div_iff₀ pw).mpr (lower lo)
  have mid := div_le_div_of_nonneg_right
    (show (cStarRect a b : ℝ) ≤ rectangleDeficiency a b from Nat.cast_le.mpr (Nat.sub_le _ _)) pw.le
  obtain ⟨bound, range⟩ := upper m hi
  have right := (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (rectangleDeficiency_le_diagonal ha hb)) pw.le).trans_lt (bound m range.2.le)
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith only [left, mid, right]

/-- Uniform over every pair of positive integer sides with large minimum. -/
theorem cStarRect_uniform (band : HosonoBand) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ {a b : ℕ}, K ≤ min a b →
      |(cStarRect a b : ℝ) / ((min a b : ℕ) : ℝ) ^ (3 / 8 : ℝ) - kappa| < ε := by
  obtain ⟨K, both⟩ := rectangle_uniform band he
  exact ⟨K, fun {_ _} large => (both large).2⟩

/-- The difference from the diagonal is o(k^(3/8)) simultaneously at
all widths a ≥ k. No exact monotonicity in the shorter side is used. -/
theorem uniform_diagonal_gap (band : HosonoBand) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℕ, k ≤ a →
      |(cStarRect a k : ℝ) - (cStarRect k k : ℝ)| < ε * (k : ℝ) ^ (3 / 8 : ℝ) := by
  obtain ⟨K, test⟩ := cStarRect_uniform band (half_pos he)
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0] with k large hk
  intro a le
  have x := test (a := a) (b := k) (by rwa [min_eq_right le])
  have y := test (a := k) (b := k) (by rwa [min_self])
  rw [min_eq_right le] at x
  rw [min_self] at y
  have pos : 0 < (k : ℝ) ^ (3 / 8 : ℝ) := by positivity
  rw [← div_lt_iff₀ pos, ← abs_of_pos pos, ← abs_div, sub_div]
  obtain ⟨xl, xu⟩ := abs_lt.mp x
  obtain ⟨yl, yu⟩ := abs_lt.mp y
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end SquarePacking.Deficiency.Rectangle
