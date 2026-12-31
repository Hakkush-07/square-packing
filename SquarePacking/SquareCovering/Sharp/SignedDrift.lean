module

public import SquarePacking.SquareCovering.Sharp.TileMoments
public import SquarePacking.WastedSpace.SharpWaste.ScaledProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all SquarePacking.WastedSpace.SharpWaste.PhaseVariation

/-! # Absolute drift and the unit character on a covering -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {ι : Type*}

private theorem variation (s : Finset ι) {a b : ℝ} (H A : ℝ → ℝ)
    (mono : ∀ u v, u ≤ v → |H v - H u| ≤ A v - A u)
    (f J : ι → ℝ → ℝ) (B : ι → ℝ)
    (budget : ∀ i, ∀ t, 0 ≤ J i t ∧ J i t ≤ B i)
    (step : ∀ i, ∀ u v, u ≤ v →
      ‖gridPhase (f i v) - gridPhase (f i u)‖ ≤ J i v - J i u) :
    eVariationOn (fun t => gridPhase (H t + ∑ i ∈ s, f i t)) (Icc a b) ≤
      ENNReal.ofReal (2 * Real.pi * (A b - A a) + ∑ i ∈ s, B i) := by
  let V := fun t => 2 * Real.pi * A t + ∑ i ∈ s, J i t
  apply le_trans (b := ENNReal.ofReal (V b - V a))
  · apply variation_le
    intro u v huv
    have lift := norm_gridPhase_sub_le (H v) (H u)
    have cost := lift.trans (mul_le_mul_of_nonneg_left (mono u v huv) (by positivity))
    have rest := (phase_sum_dist s (fun i => f i v) (fun i => f i u)).trans
      (Finset.sum_le_sum fun i _ => step i u v huv)
    rw [Finset.sum_sub_distrib] at rest
    apply (phase_add_dist ..).trans
    exact (add_le_add cost rest).trans_eq (by unfold V; ring)
  · apply ENNReal.ofReal_le_ofReal
    have endcost := Finset.sum_le_sum (s := s) (fun i _ => (budget i b).2)
    have start := Finset.sum_nonneg (s := s) (fun i _ => (budget i a).1)
    unfold V
    linarith only [endcost, start]

/-- The product of the tile factors is a unit character even at a multiple
point. In the lift the drift can have either sign, so charge its absolute value. -/
def lineCost (tile : ι → UnitSquare) (s : Finset ι) (R x : ℝ) : ℝ :=
  2 * Real.pi * (∫ t in spanI R, |lineDrift tile s (x, t)|) +
    ∑ i ∈ s, jumpCost (tile i) x

theorem lineCost_nonneg (tile : ι → UnitSquare) (s : Finset ι) (R x : ℝ) :
    0 ≤ lineCost tile s R x :=
  add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))
    (Finset.sum_nonneg fun _ _ => jumpCost_nonneg ..)

theorem line_variation (tile : ι → UnitSquare)
    (s : Finset ι) {R : ℝ} (hR : 0 ≤ R) (x : ℝ)
    (cover : ∀ t ∈ spanI R, ∀ i, (x, t) ∈ (tile i).openTile → i ∈ s) :
    eVariationOn (fun t => axialPhase tile (x, t)) (spanI R) ≤
      ENNReal.ofReal (lineCost tile s R x) := by
  let A := fun u => ∫ t in (0 : ℝ)..u, |lineDrift tile s (x, t)|
  have hi (u v) : IntervalIntegrable (fun t => |lineDrift tile s (x, t)|) volume u v := by
    have j : Integrable (fun t => ∑ i ∈ s, forwardRate (tile i) (x, t)) :=
      integrable_finsetSum s fun i _ => integrable_rate_section _ _
    exact (intervalIntegrable_const.sub j.intervalIntegrable).abs
  have sub (u v : ℝ) (huv : u ≤ v) :
      A v - A u = ∫ t in Icc u v, |lineDrift tile s (x, t)| := by
    unfold A
    rw [intervalIntegral.integral_interval_sub_left (hi ..) (hi ..),
      intervalIntegral.integral_of_le huv, integral_Icc_eq_integral_Ioc]
  have mono (u v : ℝ) (huv : u ≤ v) :
      |driftLift tile s x v - driftLift tile s x u| ≤ A v - A u := by
    rw [sub u v huv, driftLift_sub _ _ _ huv]
    exact abs_integral_le_integral_abs
  choose J hj step using fun i => exists_jump_bound (tile i) x
  have V := variation s (a := -R) (b := R) (driftLift tile s x) A mono
    (fun i => chordResidual (tile i) x) J (fun i => jumpCost (tile i) x) hj step
  rw [sub _ _ (neg_le_self hR)] at V
  refine le_trans (le_of_eq (eVariationOn.eq_of_eqOn ?_)) V
  intro t ht
  have sum : (∑' i, tileForward (tile i) (x, t)) = ∑ i ∈ s, tileForward (tile i) (x, t) :=
    tsum_eq_sum (fun i hi => indicator_of_notMem (fun hp => hi (cover t ht i hp)) _)
  simp only [axialPhase, sum, driftLift, chordResidual, Finset.sum_sub_distrib]
  congr 1
  ring

theorem unit_measurable [Countable ι] (tile : ι → UnitSquare) :
    Measurable (axialPhase tile) :=
  continuous_gridPhase.measurable.comp
    (measurable_snd.sub (Measurable.tsum fun i => measurable_tileForward (tile i)))

end SquarePacking.SquareCovering.Sharp
