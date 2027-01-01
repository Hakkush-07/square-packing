module

public import SquarePacking.Deficiency.Rectangle.Boards
public import SquarePacking.Deficiency.Rectangle.Padding
public import SquarePacking.Deficiency.Rectangle.TwoWalls
public import SquarePacking.Deficiency.WallSequence.Passage
import SquarePacking.Deficiency.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Sharp lower bound for shortening one side of a square

The construction of the low-waste boards and all four wall costs takes
place before the choice of a horizontal wall. No band estimate is used.
-/

public section

open Filter Topology

namespace SquarePacking.Deficiency.Rectangle

open WallSequence

theorem diagonal_bdd : IsBoundedUnder (· ≤ ·) atTop
    (fun k : ℕ => (horizontalDeficiency k k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)) := by
  apply isBoundedUnder_of_eventually_le (a := 18000)
  filter_upwards [Coefficients.normalized_eventually_le, eventually_gt_atTop 0] with k h hk
  exact (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (horizontalDeficiency_le_packingDeficiency hk)) (by positivity)).trans h

/-- Every sequence of width-compressed boards with growing cutoff ranges
obeys the sharp two-wall bound. -/
theorem coefficient_of_boards {c : ℝ} (pc : 0 < c) (q : ℕ → Board c)
    (grow : Tendsto (fun n => (q n).r) atTop atTop)
    (width : ∀ n, (q n).original.StrictlyCompressed) : kappa ≤ c := by
  apply two_wall_coefficient pc (fun n => (q n).lowCost) (fun n => (q n).midCost)
    (fun j n => (q n).highCost j) (Board.total_eventually grow)
  intro pick i l b h inc side low mid high bound fl fb fh
  have limits : Limits (q ∘ pick) i l b h :=
    ⟨grow.comp inc.tendsto_atTop, low, mid, high, bound, fl, fb, fh⟩
  exact limits.horizontal_tests pc (fun n => width (pick n)) side

/-- The first deletion count allowing a decrease of the width at full height. -/
theorem diagonal_liminf : kappa ≤
    liminf (fun k : ℕ => (horizontalDeficiency k k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)) atTop := by
  by_contra! bad
  obtain ⟨c, lo, hi⟩ := exists_between (max_lt kappa_pos bad)
  obtain ⟨pc, above⟩ := max_lt_iff.mp lo
  have small := frequently_lt_of_liminf_lt diagonal_bdd.isCoboundedUnder_ge above
  have stages (r : ℕ) : ∃ p : Board c, p.r = r ∧ p.original.StrictlyCompressed := by
    obtain ⟨k, tiny, ready⟩ := (small.and_eventually (choose_horizontal pc r)).exists
    obtain ⟨p, hr, _, _, width, _⟩ := ready tiny.le
    exact ⟨p, hr, width⟩
  choose q hq width using stages
  apply hi.not_ge
  exact coefficient_of_boards pc q (by simp only [hq]; exact tendsto_id) width

/-- The same lower coefficient holds for the last unsuccessful count. -/
theorem diagonal_cStar_liminf : kappa ≤
    liminf (fun k : ℕ => (cStarRect k k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)) atTop := by
  let f := fun k : ℕ => (cStarRect k k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)
  have below : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => by unfold f; positivity)
  have above : IsBoundedUnder (· ≤ ·) atTop f := by
    apply diagonal_bdd.mono_le
    filter_upwards with k
    unfold f cStarRect
    rw [rectangleDeficiency_self]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  have one : Tendsto (fun k : ℕ => 1 / (k : ℝ) ^ (3 / 8 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Band.power_growth (by norm_num))
  have le := liminf_add_le one.isBoundedUnder_ge one.isBoundedUnder_le below
    above.isCoboundedUnder_ge
  have eq : (fun k : ℕ => (horizontalDeficiency k k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)) =ᶠ[atTop]
      (fun k : ℕ => 1 / (k : ℝ) ^ (3 / 8 : ℝ)) + f := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [← rectangleDeficiency_self, rectangleDeficiency_eq_cStarRect_add_one hk hk,
      Nat.cast_add_one, add_div, Pi.add_apply, add_comm]
  rw [← liminf_congr eq, one.limsup_eq, zero_add] at le
  exact diagonal_liminf.trans le

/-- Padding gives a single lower threshold at every width up to the height. -/
theorem narrow_lower {c : ℝ} (hc : c < kappa) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ k →
      c * (k : ℝ) ^ (3 / 8 : ℝ) < horizontalDeficiency n k := by
  have low := eventually_lt_of_lt_liminf (hc.trans_le diagonal_liminf)
    (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => by positivity))
  filter_upwards [low, eventually_gt_atTop 0] with k h hk
  intro n hn le
  exact ((lt_div_iff₀ (by positivity)).mp h).trans_le
    (Nat.cast_le.mpr (diagonal_le_horizontalDeficiency hn le))

end SquarePacking.Deficiency.Rectangle
