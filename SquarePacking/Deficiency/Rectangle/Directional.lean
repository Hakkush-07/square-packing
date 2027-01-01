module

public import SquarePacking.Deficiency.Rectangle.Lower
import Mathlib.Tactic.Linarith

/-! # The uniform lower coefficient for one or either direction

The height threshold precedes the choice of width. Padding a narrow
board up to the diagonal only decreases the directional deletion count.
The two-wall estimate applies at every larger width.
-/

public section

open Filter Topology

namespace SquarePacking.Deficiency.Rectangle

open WallSequence

/-- One threshold on the height works for every positive integer width. -/
theorem horizontal_lower {c : ℝ} (hc : c < kappa) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0 < n →
      c * (k : ℝ) ^ (3 / 8 : ℝ) < horizontalDeficiency n k := by
  obtain ⟨C, hC, small⟩ := exists_between (max_lt kappa_pos hc)
  obtain ⟨pos, above⟩ := max_lt_iff.mp hC
  by_contra bad
  have stages (r : ℕ) : ∃ p : Board C, p.r = r ∧ p.original.StrictlyCompressed := by
    by_contra fail
    apply bad
    filter_upwards [choose_wide pos r] with k make
    intro n hn
    by_contra! low
    have cost := horizontalDeficiency_antitone hn (le_max_left n k) k
    obtain ⟨p, hr, _, _, width, _⟩ := make (max n k) (le_max_right ..)
      ((Nat.cast_le.mpr cost).trans (low.trans
        (mul_le_mul_of_nonneg_right above.le (by positivity))))
    exact fail ⟨p, hr, width⟩
  choose q hq width using stages
  exact small.not_ge (coefficient_of_boards pos q (by simp only [hq]; exact tendsto_id) width)

/-- Both directions are bounded below in terms of the shorter side. -/
theorem rectangle_lower {c : ℝ} (hc : c < kappa) :
    ∃ K : ℕ, ∀ {a b : ℕ}, K ≤ min a b →
      c * ((min a b : ℕ) : ℝ) ^ (3 / 8 : ℝ) < rectangleDeficiency a b := by
  obtain ⟨C, hC, small⟩ := exists_between (max_lt kappa_pos hc)
  obtain ⟨pos, above⟩ := max_lt_iff.mp hC
  obtain ⟨K, lower⟩ := eventually_atTop.mp (horizontal_lower small)
  refine ⟨max 1 K, ?_⟩
  intro a b large
  obtain ⟨positive, bound⟩ := max_le_iff.mp large
  obtain ⟨ha, hb⟩ := le_min_iff.mp positive
  have mono {n : ℕ} (h : min a b ≤ n) :
      c * ((min a b : ℕ) : ℝ) ^ (3 / 8 : ℝ) ≤ C * (n : ℝ) ^ (3 / 8 : ℝ) :=
    (mul_le_mul_of_nonneg_right above.le (by positivity)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num)) pos.le)
  conv_rhs => rw [rectangleDeficiency, Nat.cast_min]
  exact lt_min ((mono (min_le_right ..)).trans_lt (lower b (bound.trans (min_le_right ..)) a ha))
    ((mono (min_le_left ..)).trans_lt (lower a (bound.trans (min_le_left ..)) b hb))

/-- The one-tile correction also preserves the lower coefficient uniformly. -/
theorem cStarRect_lower {c : ℝ} (hc : c < kappa) :
    ∃ K : ℕ, ∀ {a b : ℕ}, K ≤ min a b →
      c * ((min a b : ℕ) : ℝ) ^ (3 / 8 : ℝ) < cStarRect a b := by
  obtain ⟨C, above, small⟩ := exists_between hc
  obtain ⟨K, lower⟩ := rectangle_lower small
  have growth := Band.power_growth (by norm_num : (0 : ℝ) < 3 / 8)
  obtain ⟨J, big⟩ := eventually_atTop.mp (growth.eventually_ge_atTop (1 / (C - c)))
  refine ⟨max 1 (max K J), ?_⟩
  intro a b large
  obtain ⟨pos, rest⟩ := max_le_iff.mp large
  obtain ⟨ha, hb⟩ := le_min_iff.mp pos
  obtain ⟨hk, hj⟩ := max_le_iff.mp rest
  have h := lower hk
  rw [rectangleDeficiency_eq_cStarRect_add_one ha hb, Nat.cast_add_one] at h
  linarith only [h, (div_le_iff₀ (sub_pos.mpr above)).mp (big _ hj)]

end SquarePacking.Deficiency.Rectangle
