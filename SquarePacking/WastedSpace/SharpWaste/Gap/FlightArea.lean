module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Area marginals and exact reversal for fixed flights
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval

variable {v : Point → ℝ} {s h u : ℝ} (F : TransverseFlow v s)

theorem flight_integral (hv : ContDiff ℝ 1 v) (h : ℝ) {g : Point → ℝ≥0∞}
    (mg : Measurable g) :
    (∫⁻ z, g z ∂flightMeasure F h) =
      ∫⁻ t, ∫⁻ b, flightWeight F h (t,b) * g (t,b) := by
  rw [flightMeasure,lintegral_withDensity_eq_lintegral_mul _ (weight_measurable F hv h) mg,
    Measure.volume_eq_prod,lintegral_prod _ ((weight_measurable F hv h).mul mg).aemeasurable]
  rfl

theorem arrival_area (hv : ContDiff ℝ 1 v) (hu : u ∈ uIcc 0 h)
    {g : Point → ℝ≥0∞} (mg : Measurable g) :
    (∫⁻ z, g (arrival F u z) ∂flightMeasure F h) ≤ ∫⁻ z, g z := by
  rw [flight_integral F hv h (g := fun z => g (arrival F u z))
      (mg.comp (arrival_continuous F u).measurable),
    Measure.volume_eq_prod,lintegral_prod_symm _ mg.aemeasurable,
    ← lintegral_add_right_eq_self (fun t => ∫⁻ x, g (x,t)) u]
  apply lintegral_mono
  intro t
  apply le_trans _ (F.lintegral_section hv (t + u) (fun x => g (x,t + u))).le
  exact lintegral_mono fun b => mul_le_mul_left (weight_le F hu (t,b)) _

/-- Every intermediate point, including both endpoints, has area
marginal dominated by Lebesgue measure, for either sign of h. -/
theorem flight_marginal (hv : ContDiff ℝ 1 v) (hu : u ∈ uIcc 0 h) :
    (flightMeasure F h).map (arrival F u) ≤ volume := by
  refine Measure.le_iff.mpr fun X mx => ?_
  have b := arrival_area F hv hu (g := X.indicator fun _ => 1) (measurable_const.indicator mx)
  rw [← lintegral_map (measurable_const.indicator mx) (arrival_continuous F u).measurable,
    lintegral_indicator mx,setLIntegral_const,one_mul,
    lintegral_indicator mx,setLIntegral_const,one_mul] at b
  exact b

/-- Reverse time with the same label. This also applies to a test
that imposes a restriction on a pair of endpoints. -/
theorem flight_reverse (hv : ContDiff ℝ 1 v) (h : ℝ) {g : Point → Point → ℝ≥0∞}
    (mg : Measurable (Function.uncurry g)) :
    (∫⁻ z, g (arrival F 0 z) (arrival F h z) ∂flightMeasure F h) =
      ∫⁻ z, g (arrival F (-h) z) (arrival F 0 z) ∂flightMeasure F (-h) := by
  have m (a b : ℝ) : Measurable (fun z => g (arrival F a z) (arrival F b z)) :=
    mg.comp ((arrival_continuous F a).prodMk (arrival_continuous F b)).measurable
  rw [flight_integral F hv h (m 0 h),flight_integral F hv (-h) (m (-h) 0),
    ← lintegral_add_right_eq_self (fun t => ∫⁻ b, flightWeight F (-h) (t,b) *
      g (arrival F (-h) (t,b)) (arrival F 0 (t,b))) h]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro b
  have eq : flightWeight F (-h) (t + h,b) = flightWeight F h (t,b) := weight_reverse F h (t,b)
  rw [eq]
  simp [arrival]

end SquarePacking.WastedSpace.SharpWaste.Gap
