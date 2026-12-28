module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MaterialCuts
public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightLower
import Mathlib.Tactic.Linarith

/-! # Distortion on disjoint steps with label-dependent endpoints -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v : Point → ℝ} {s : ℝ} {F : TransverseFlow v s}

def stepFlux (F : TransverseFlow v s) (y a b : ℝ) :=
  ∫⁻ t in uIoc a b, density F t y

theorem step_distortion (hv : ContDiff ℝ 1 v) {y a b t u : ℝ}
    (ht : t ∈ uIcc a b) (hu : u ∈ uIcc a b) :
    ENNReal.ofReal |F.jacobian t y - F.jacobian u y| ≤ stepFlux F y a b := by
  let f := fun z => transverseDerivative v (F.position z y,z) * F.jacobian z y
  have cont : Continuous f :=
    ((continuous_transverseDerivative hv).comp
      ((F.continuous_trajectory y).prodMk continuous_id)).mul
      ((F.continuous_jacobian hv).comp (continuous_id.prodMk continuous_const))
  apply (Spans.displacement cont (fun z => F.hasDerivAt_jacobian_time hv z y) u t).trans
  unfold stepFlux
  rw [uIoc,restrict_Ioc_eq_restrict_Icc]
  apply le_trans _ (lintegral_mono_set (uIcc_subset_Icc hu ht))
  apply le_of_eq
  apply lintegral_congr
  intro z
  dsimp only [f,density]
  rw [abs_mul,abs_of_pos (F.jacobian_pos z y),mul_comm,ENNReal.ofReal_mul (F.jacobian_pos ..).le]

theorem step_jacobian (hv : ContDiff ℝ 1 v) {y a b t u : ℝ}
    (ht : t ∈ uIcc a b) (hu : u ∈ uIcc a b) :
    ENNReal.ofReal (F.jacobian t y) ≤ ENNReal.ofReal (F.jacobian u y) + stepFlux F y a b := by
  rw [← tsub_le_iff_left,← ENNReal.ofReal_sub _ (F.jacobian_pos ..).le]
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (step_distortion hv ht hu)

/-- The integral is over the whole chain. Extending each step separately
to the whole time axis would introduce the number of samples. -/
theorem partition_flux (hv : ContDiff ℝ 1 v) {I : Finset ℕ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ y, SeparatedSteps I (a y) (b y)) :
    (∫⁻ y, ∑ i ∈ I, stepFlux F y (a y i) (b y i)) ≤ ∫⁻ t, lineFlux v t := by
  rw [← (label_flux F hv).2]
  exact lintegral_mono fun y => (h y).incoming volume (fun t => density F t y)

theorem step_flux_measurable (hv : ContDiff ℝ 1 v) {a b : ℝ → ℝ}
    (ma : Measurable a) (mb : Measurable b) :
    Measurable (fun y => stepFlux F y (a y) (b y)) := by
  have md : Measurable (Function.uncurry (density F)) :=
    (F.continuous_jacobian hv).measurable.ennreal_ofReal.mul
      (((continuous_transverseDerivative hv).comp
        (F.continuous_position.prodMk continuous_fst)).abs.measurable.ennreal_ofReal)
  have m : MeasurableSet {p : Point | p.2 ∈ uIoc (a p.1) (b p.1)} :=
    (measurableSet_lt ((ma.min mb).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((ma.max mb).comp measurable_fst))
  have hm : Measurable (Function.uncurry fun y =>
      (uIoc (a y) (b y)).indicator (fun t => density F t y)) :=
    (md.comp measurable_swap).indicator m
  simpa only [stepFlux,lintegral_indicator measurableSet_uIoc] using
    hm.lintegral_prod_right (ν := volume)

end SquarePacking.WastedSpace.SharpWaste.Gap
