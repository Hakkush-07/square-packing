module

public import SquarePacking.Deficiency.Rectangle.Band
public import SquarePacking.Deficiency.Rectangle.Optimization
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Ring

/-! # Upper bounds for shrinking one side of a rectangle

Only the right band is used. The same error constant works for every
width at least the nominal band width, even below the diagonal.
All construction bounds explicitly assume `HosonoBand`.
-/

public section

open Filter Topology

namespace SquarePacking.Deficiency.Rectangle

open Band

/-- Uniform in the integer width n, starting at the band width itself. -/
theorem horizontal_upper (band : HosonoBand) :
    ∃ E > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, width k ≤ n →
      (horizontalDeficiency n k : ℝ) ≤
        kappa * (k : ℝ) ^ (3 / 8 : ℝ) + E * (k : ℝ) ^ (7 / 20 : ℝ) := by
  obtain ⟨C, hc, pack⟩ := band
  obtain ⟨E, he, bound⟩ := two_ends_upper hc
  refine ⟨E, he, ?_⟩
  filter_upwards [pack, bound, width_range] with k spec price range
  obtain ⟨j, N, hj, ⟨P⟩, endCost⟩ := spec
  intro n hn
  exact (horizontal_le range.1 hn hj.le P).trans
    ((mul_le_mul_of_nonneg_left endCost (by norm_num)).trans price)

theorem diagonal_upper (band : HosonoBand) :
    ∃ E > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (horizontalDeficiency k k : ℝ) ≤
      kappa * (k : ℝ) ^ (3 / 8 : ℝ) + E * (k : ℝ) ^ (7 / 20 : ℝ) := by
  obtain ⟨E, he, upper⟩ := horizontal_upper band
  refine ⟨E, he, ?_⟩
  filter_upwards [upper, width_range] with k h range using h k range.2.le

/-- One cutoff on the shorter side works for both deletion thresholds. -/
theorem rectangle_upper (band : HosonoBand) :
    ∃ E > (0 : ℝ), ∃ K : ℕ, ∀ {a b : ℕ}, K ≤ min a b →
      (cStarRect a b : ℝ) ≤ (rectangleDeficiency a b : ℝ) ∧
      (rectangleDeficiency a b : ℝ) ≤
        kappa * ((min a b : ℕ) : ℝ) ^ (3 / 8 : ℝ) + E * ((min a b : ℕ) : ℝ) ^ (7 / 20 : ℝ) := by
  obtain ⟨E, he, diag⟩ := diagonal_upper band
  obtain ⟨K, upper⟩ := eventually_atTop.mp diag
  refine ⟨E, he, max 1 K, ?_⟩
  intro a b h
  obtain ⟨pos, large⟩ := max_le_iff.mp h
  obtain ⟨ha, hb⟩ := le_min_iff.mp pos
  exact ⟨Nat.cast_le.mpr (Nat.sub_le _ _),
    (Nat.cast_le.mpr (rectangleDeficiency_le_diagonal ha hb)).trans (upper _ large)⟩

private theorem normalize {x E : ℝ} {k : ℕ} (hk : 0 < k)
    (h : x ≤ kappa * (k : ℝ) ^ (3 / 8 : ℝ) + E * (k : ℝ) ^ (7 / 20 : ℝ)) :
    x / (k : ℝ) ^ (3 / 8 : ℝ) ≤ kappa + E / (k : ℝ) ^ (1 / 40 : ℝ) := by
  rw [show (7 / 20 : ℝ) = 3 / 8 - 1 / 40 by norm_num, Real.rpow_sub (Nat.cast_pos.mpr hk)] at h
  rw [div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

private theorem normalized_limit (E : ℝ) :
    Tendsto (fun k : ℕ => kappa + E / (k : ℝ) ^ (1 / 40 : ℝ)) atTop (𝓝 kappa) := by
  have h : Tendsto (fun k : ℕ => E / (k : ℝ) ^ (1 / 40 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (power_growth (by norm_num))
  simpa using h.const_add kappa

/-- The normalized estimate remains uniform over the entire width range. -/
theorem horizontal_ratio_upper (band : HosonoBand) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, width k ≤ n →
      (horizontalDeficiency n k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ) < kappa + ε := by
  obtain ⟨E, _, upper⟩ := horizontal_upper band
  filter_upwards [upper, eventually_gt_atTop 0,
    (normalized_limit E).eventually (gt_mem_nhds (lt_add_of_pos_right kappa hε))] with k h hk lt
  exact fun n hn => (normalize hk (h n hn)).trans_lt lt

theorem diagonal_limsup (band : HosonoBand) :
    limsup (fun k : ℕ => (horizontalDeficiency k k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)) atTop ≤
      kappa := by
  obtain ⟨E, _, upper⟩ := diagonal_upper band
  have low : IsBoundedUnder (· ≥ ·) atTop
      (fun k : ℕ => (horizontalDeficiency k k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)) :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => by positivity)
  have lim := normalized_limit E
  refine (limsup_le_limsup ?_ low.isCoboundedUnder_le lim.isBoundedUnder_le).trans_eq lim.limsup_eq
  filter_upwards [upper, eventually_gt_atTop 0] with k h hk using normalize hk h

end SquarePacking.Deficiency.Rectangle
