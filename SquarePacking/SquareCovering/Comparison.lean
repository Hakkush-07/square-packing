module

public import SquarePacking.SquareCovering.Order
public import SquarePacking.WastedSpace.Orientations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Covering excess and packing waste away from integers -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

open WastedSpace

/-- The upper comparison uses just the covering construction and the
packing lower bound, uniformly for every budget of at least three. -/
theorem excess_le_waste {δ : ℝ} (hd : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, δ ≤ integerDistance L →
      ∀ {b : ℕ∞}, 3 ≤ b → excess b L ≤ C * minimumWaste L := by
  obtain ⟨c, hc, lower⟩ := minimumWaste_away_from_integers
  refine ⟨614400 / (c * δ ^ (3 / 5 : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (1 / δ)] with L hl le gap b hb
  apply (excess_three_fifths_upper hb hl).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [lower hd le gap]

theorem waste_le_excess {δ : ℝ} (hd : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, δ ≤ integerDistance L →
      ∀ {b : ℕ∞}, 1 ≤ b → minimumWaste L ≤ C * excess b L := by
  obtain ⟨c, hc, lower⟩ := excess_away_from_next_integer hd
  refine ⟨1800 / c, by positivity, ?_⟩
  filter_upwards [lower, eventually_ge_atTop (2000 ^ 5)] with L lo hl gap b hb
  have ceil : integerDistance L ≤ (⌈L⌉₊ : ℝ) - L := by
    have le := integerDistance_le L (⌈L⌉₊ : ℕ)
    rw [Int.cast_natCast, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil L))] at le
    exact le
  apply (minimumWaste_three_fifths_upper hl).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [lo (gap.trans ceil) hb]

/-- Both directions use constants independent of the orientation
budget. In particular this compares unrestricted and three-angle covers
with the same packing problem. -/
theorem half_integer_comparison :
    ∃ D > (0 : ℝ), ∃ F > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {b : ℕ∞}, 3 ≤ b →
      let x := (k : ℝ) + 1 / 2
      excess b x ≤ D * minimumWaste x ∧ minimumWaste x ≤ F * excess b x := by
  obtain ⟨D, hd, lower⟩ := excess_le_waste (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨F, hf, upper⟩ := waste_le_excess (by norm_num : (0 : ℝ) < 1 / 2)
  have lim : Tendsto (fun k : ℕ => (k : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  refine ⟨D, hd, F, hf, ?_⟩
  filter_upwards [lim.eventually lower, lim.eventually upper] with k lo up b hb
  have dist : integerDistance ((k : ℝ) + 1 / 2) = 1 / 2 := by
    rw [integerDistance, show (k : ℝ) + 1 / 2 = k + 2⁻¹ by simp [one_div],
      round_natCast_add, round_two_inv, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [show (k : ℝ) + 2⁻¹ - (k + 1) = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]
  exact ⟨lo dist.ge hb, up dist.ge (le_trans (by norm_num) hb)⟩

end SquarePacking.SquareCovering
