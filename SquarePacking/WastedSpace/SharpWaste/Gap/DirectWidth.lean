module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClippedStep
public import SquarePacking.WastedSpace.SharpWaste.Gap.Delay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Testing the two integrated phase estimates on the original windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

/-- Either order of the two high turns gives the same chord bound. -/
private theorem signed_chord {u v b : ℝ} {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (lag : |u - v| ∈ Icc (b ^ 2 / 2048) (1 / 2)) :
    4 * (b ^ 2 / 1024) / 3 ≤ ‖z - w‖ + ‖z * gridPhase u - w * gridPhase v‖ := by
  rcases le_total v u with ge|le
  · rw [abs_of_nonneg (sub_nonneg.mpr ge)] at lag
    exact initial_cost hz (by positivity) (by linarith [lag.1,sq_nonneg b]) lag.2
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le)] at lag
  rw [norm_sub_rev z w,norm_sub_rev (z * gridPhase u)]
  exact initial_cost hw (by positivity) (by linarith [lag.1,sq_nonneg b]) lag.2

/-- Use the full final mean already paid by the trace estimate. Only
the first and last quarters need a separation of entry times. -/
theorem quarter_cost {w b : ℝ} (pw : 0 < w) {D : ℝ → ℂ} {Q : ℝ → ℝ}
    (md : Measurable D) (unit : ∀ t, ‖D t‖ = 1) (mq : Measurable Q) (z : ℝ)
    (lag : ∀ t ∈ endQuarters w, |Q (z + t.1) - Q (z + t.2)| ∈ Icc (b ^ 2 / 2048) (1 / 2)) :
    b ^ 2 / 12288 ≤ clippedMean D (offsetPairs w) (b ^ 2) z +
      pairMean (fun x => D x * gridPhase (Q x)) (offsetPairs w) z := by
  let H := fun x => D x * gridPhase (Q x)
  have mh : Measurable H := md.mul (continuous_gridPhase.measurable.comp mq)
  have uh (x) : ‖H x‖ = 1 := by simp [H,unit,norm_gridPhase]
  let := pair_probability pw
  obtain ⟨ms,mass,_⟩ := end_quarters pw
  have paid := clip_cost (μ := offsetPairs w) _ ms (measure_ne_top _ _) mass.ge
    (by positivity : 0 ≤ b ^ 2 / 1024) _ _ (unit_pair_integrable md unit _ z)
    (unit_pair_integrable mh uh _ z) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun t ht => signed_chord (unit _) (unit _) (lag t ht))
  rw [show b ^ 2 / 12288 = b ^ 2 / 1024 / 12 by ring]
  exact paid.trans (add_le_add (min_le_min (by linarith [sq_nonneg b]) le_rfl) le_rfl)

/-- Sum directly over the selected starting positions in each block.
There is no auxiliary measure on pairs of block indices and positions. -/
theorem direct_width {w b : ℝ} (pw : 0 < w) {I : Finset ℕ}
    {D : ℕ → ℝ → ℂ} {Q : ℕ → ℝ → ℝ} {V U : ℕ → Set ℝ}
    (md : ∀ i ∈ I, Measurable (D i)) (unit : ∀ i ∈ I, ∀ t, ‖D i t‖ = 1)
    (mq : ∀ i ∈ I, Measurable (Q i))
    (mv : ∀ i ∈ I, MeasurableSet (V i)) (sub : ∀ i ∈ I, V i ⊆ U i)
    (lag : ∀ i ∈ I, ∀ z ∈ V i, ∀ t ∈ endQuarters w,
      |Q i (z + t.1) - Q i (z + t.2)| ∈ Icc (b ^ 2 / 2048) (1 / 2)) :
    ENNReal.ofReal (b ^ 2 / 12288) * (∑ i ∈ I, volume (V i)) ≤
      (∑ i ∈ I, clippedValue (D i) (b ^ 2) w (U i)) +
      ∑ i ∈ I, ∫⁻ z in V i,
        ENNReal.ofReal (pairMean (fun x => D i x * gridPhase (Q i x)) (offsetPairs w) z) := by
  let := pair_probability pw
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  apply le_trans _ (add_le_add (lintegral_mono_set (sub i hi)) le_rfl)
  rw [← setLIntegral_const,← lintegral_add_left
    (clippedMean_measurable (md i hi) (offsetPairs w) (b ^ 2)).ennreal_ofReal]
  apply setLIntegral_mono' (mv i hi)
  intro z hz
  exact (ENNReal.ofReal_le_ofReal (quarter_cost pw (md i hi) (unit i hi) (mq i hi) z
    (lag i hi z hz))).trans ENNReal.ofReal_add_le

end SquarePacking.WastedSpace.SharpWaste.Gap
