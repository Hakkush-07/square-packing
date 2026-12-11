module

public import SquarePacking.CubePacking.Asymptotics.AngularMoment
public import SquarePacking.HypercubePacking.FaceSections

/-! # From a local flux estimate to smoothed conservation

Integrating the waste seen by a translating window counts every uncovered point
with weight exactly the volume of the window. This is the local-to-global step
of the conservation argument, specialized to the angular weight. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Convolution ENNReal

namespace SquarePacking.HypercubePacking

/-- The geometric test estimate for translates of one kernel. Here K is a fixed
finite-volume window and U is the actual uncovered set of the packing. -/
@[expose] def CubicLocalAngularConservation (φ : Point 3 → ℝ) (K : Set (Point 3)) (B : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (s : ℝ) (P : Packing 3 (Fin n) s), 0 ≤ s → s < k →
    ∀ x : Point 3, |∑ j, ∫ y, P.angularComponent j y * fderiv ℝ φ (x - y) (Pi.single j 1)| ≤
      B * volume.real (P.uncovered ∩ {y | x - y ∈ K})

private theorem window_volume_convolution {U K : Set (Point 3)} (hU : MeasurableSet U)
    (hK : MeasurableSet K) (x : Point 3) :
    (U.indicator (fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      K.indicator (fun _ => (1 : ℝ))) x = volume.real (U ∩ {y | x - y ∈ K}) := by
  classical
  have hsub : Measurable (fun y : Point 3 => x - y) := measurable_const.sub measurable_id
  have hm : MeasurableSet (U ∩ {y | x - y ∈ K}) := hU.inter (hK.preimage hsub)
  rw [convolution_def, ← integral_indicator_one hm]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hu : y ∈ U <;> by_cases hk : x - y ∈ K <;> simp [hu, hk, Set.indicator]

/-- Fubini turns local control by the uncovered volume in a translated window into
global L¹ control of the smoothed angular divergence. -/
theorem smoothed_conservation_of_local {φ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 φ)
    (compact : HasCompactSupport φ) {K : Set (Point 3)} (hK : MeasurableSet K)
    (hKfin : volume K ≠ ⊤) {B : ℝ} (hB : 0 ≤ B) (localBound : CubicLocalAngularConservation φ K B) :
    CubicSmoothedConservation φ (B * volume.real K) := by
  unfold CubicSmoothedConservation
  filter_upwards [localBound] with k hb
  intro n s P hs hsk
  let F := P.uncovered.indicator (fun _ => (1 : ℝ))
  let G := K.indicator (fun _ => (1 : ℝ))
  have hfin : volume P.uncovered ≠ ⊤ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono sdiff_subset)
  have hF : Integrable F := (integrable_indicator_iff P.measurableSet_uncovered).mpr
    (integrableOn_const hfin)
  have hG : Integrable G := (integrable_indicator_iff hK).mpr (integrableOn_const hKfin)
  let w := F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G
  have hw : Integrable w := hF.integrable_convolution _ hG
  have hmass : (∫ x, w x) = (s ^ 3 - n) * volume.real K := by
    rw [show (∫ x, w x) = (∫ x, F x) * (∫ x, G x) from
      integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hF hG]
    dsimp only [F, G]
    rw [integral_indicator_const _ P.measurableSet_uncovered, integral_indicator_const _ hK,
      P.volumeReal_uncovered hs]
    simp
  calc
    _ ≤ ∫ x, B * w x := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hw.const_mul B)
      filter_upwards with x
      rw [P.divergence_smoothedAngular_eq smooth compact]
      exact (hb n s P hs hsk x).trans_eq (congrArg (B * ·)
        (window_volume_convolution P.measurableSet_uncovered hK x).symm)
    _ = B * ((s ^ 3 - n) * volume.real K) := by rw [integral_const_mul, hmass]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (sub_le_sub_right (pow_le_pow_left₀ hs hsk.le 3) (n : ℝ))
        (show 0 ≤ volume.real K from measureReal_nonneg)
      linarith only [mul_le_mul_of_nonneg_left h hB]

end SquarePacking.HypercubePacking
