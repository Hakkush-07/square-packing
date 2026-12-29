module

public import SquarePacking.Deficiency.WallPrice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From shrinking height intervals to the wall integral

Take the packing limit first. A common threshold for the jump
cutoffs is unnecessary since the final application of Fatou is
after the limit in the length of the height interval. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Filter Spans

/-- The mass of a centered interval per unit height. -/
def meanMass (μ : Measure ℝ) (h r : ℝ) : ℝ≥0∞ :=
  μ (Icc (r - h / 2) (r + h / 2)) / ENNReal.ofReal h

private theorem mean_sweep (μ : Measure ℝ) {h : ℝ} (hh : 0 < h) :
    meanMass μ h = fun r => (ENNReal.ofReal h)⁻¹ *
      sweep μ (fun _ => 1) h (r - h / 2) := by
  funext r
  rw [meanMass, sweep, setLIntegral_const, one_mul, uIcc_of_le (by linarith),
    show r - h / 2 + h = r + h / 2 by ring, div_eq_mul_inv, mul_comm]

theorem meanMass_measurable (μ : Measure ℝ) [SFinite μ] {h : ℝ} (hh : 0 < h) :
    Measurable (meanMass μ h) := by
  rw [mean_sweep μ hh]
  exact measurable_const.mul
    ((sweep_measurable measurable_const h).comp (measurable_id.sub_const _))

/-- Exact even if the projected measure has atoms. -/
theorem meanMass_integral (μ : Measure ℝ) [SFinite μ] {h : ℝ} (hh : 0 < h) :
    ∫⁻ r, meanMass μ h r = μ univ := by
  have meas : Measurable fun x => sweep μ (fun _ => 1) h (x - h / 2) :=
    (sweep_measurable measurable_const h).comp (measurable_id.sub_const _)
  rw [mean_sweep μ hh, lintegral_const_mul _ meas,
    lintegral_sub_right_eq_self, sweep_integral measurable_const, abs_of_pos hh,
    lintegral_const, one_mul, ← mul_assoc, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top, one_mul]

/-- First let the packing index n grow, then shrink the height interval (i),
then remove the angle cutoffs (j). The first usable cutoff may depend on r. -/
theorem local_to_wall (μ : ℕ → ℕ → Measure ℝ) [∀ j n, SFinite (μ j n)]
    (h : ℕ → ℝ) (pos : ∀ i, 0 < h i) (cost : ℝ → ℝ≥0∞)
    (point : ∀ᵐ r, ∀ᶠ j in atTop, cost r ≤
      liminf (fun i => liminf (fun n => meanMass (μ j n) (h i) r) atTop) atTop) :
    ∫⁻ r, cost r ≤ liminf (fun j => liminf (fun n => μ j n univ) atTop) atTop := by
  let F := fun j i n => meanMass (μ j n) (h i)
  let G := fun j i r => liminf (fun n => F j i n r) atTop
  let H := fun j r => liminf (fun i => G j i r) atTop
  have mf (j i n : ℕ) : Measurable (F j i n) := meanMass_measurable _ (pos i)
  have mg (j i : ℕ) : Measurable (G j i) := Measurable.liminf (mf j i)
  have mh (j : ℕ) : Measurable (H j) := Measurable.liminf (mg j)
  have step (j i : ℕ) : ∫⁻ r, G j i r ≤ liminf (fun n => μ j n univ) atTop := by
    apply (lintegral_liminf_le (μ := volume) (u := atTop) (mf j i)).trans
    exact liminf_le_liminf (Eventually.of_forall fun n =>
      (meanMass_integral (μ j n) (pos i)).le)
  have bound (j : ℕ) : ∫⁻ r, H j r ≤ liminf (fun n => μ j n univ) atTop := by
    apply (lintegral_liminf_le (μ := volume) (u := atTop) (mg j)).trans
    exact (liminf_le_liminf (Eventually.of_forall (step j))).trans_eq (liminf_const _)
  have p : ∀ᵐ r, cost r ≤ liminf (fun j => H j r) atTop := by
    filter_upwards [point] with r hr
    exact (liminf_const (f := atTop) (cost r)).ge.trans (liminf_le_liminf hr)
  exact (lintegral_mono_ae p).trans ((lintegral_liminf_le mh).trans
    (liminf_le_liminf (Eventually.of_forall bound)))

end SquarePacking.Deficiency.WallPrice
