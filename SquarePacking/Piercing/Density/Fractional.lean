module

public import SquarePacking.Piercing.Fractional

/-! # Fractional piercing density

A grid of separated closed tiles and the volume cover squeeze the optimum
between the volumes of boxes whose sides differ by one.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

open Filter
open scoped ENNReal Topology

/-- Use the largest integer strictly below L. At integer sides the gap
ensures that closed tiles can still be separated. -/
theorem ceil_le_fractionalNumber (d : ℕ) {L : ℝ} (h : 1 < L) :
    ((⌈L⌉₊ - 1 : ℕ) : ℝ≥0∞) ^ d ≤ fractionalNumber d L := by
  have hp := Nat.ceil_pos.mpr (zero_lt_one.trans h)
  exact grid_le_fractionalNumber d (Nat.lt_ceil.mp (Nat.sub_lt hp Nat.one_pos))

theorem fractionalNumber_toReal_bounds (d : ℕ) {L : ℝ} (h : 1 < L) :
    (L - 1) ^ d ≤ (fractionalNumber d L).toReal ∧ (fractionalNumber d L).toReal ≤ L ^ d := by
  have hL := zero_lt_one.trans h
  have hfin : ENNReal.ofReal L ^ d < ∞ := ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hvol := fractionalNumber_le_volume d L
  constructor
  · have hlo := ENNReal.toReal_mono (hvol.trans_lt hfin).ne (ceil_le_fractionalNumber d h)
    rw [ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_sub (Nat.ceil_pos.mpr hL),
      Nat.cast_one] at hlo
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h.le) (sub_le_sub_right (Nat.le_ceil L) 1) d).trans hlo
  · simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le] using
      ENNReal.toReal_mono hfin.ne hvol

/-- Fractional piercing costs asymptotically one unit of mass per unit volume. -/
theorem tendsto_fractional_density (d : ℕ) :
    Tendsto (fun L : ℝ => (fractionalNumber d L).toReal / L ^ d) atTop (𝓝 1) := by
  have lower : Tendsto (fun L : ℝ => (1 - L⁻¹) ^ d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L h
    have hL := zero_lt_one.trans h
    rw [show 1 - L⁻¹ = (L - 1) / L by rw [sub_div, div_self hL.ne', one_div], div_pow]
    exact div_le_div_of_nonneg_right (fractionalNumber_toReal_bounds d h).1
      (pow_nonneg hL.le d)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L h
    exact (div_le_one (pow_pos (zero_lt_one.trans h) d)).mpr
      (fractionalNumber_toReal_bounds d h).2

end SquarePacking.Piercing
