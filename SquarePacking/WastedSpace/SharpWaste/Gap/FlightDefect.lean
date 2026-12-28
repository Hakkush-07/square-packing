module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed discrepancy for bounded endpoint tests
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval

variable {v : Point → ℝ} {s h u : ℝ} (F : TransverseFlow v s)

variable {g : Point → ℝ≥0∞} {C : ℝ≥0∞}

theorem defect_measurable (hv : ContDiff ℝ 1 v) (h u : ℝ) :
    Measurable (weightLoss F h u) :=
  (((F.continuous_jacobian hv).measurable.comp ((measurable_fst.add_const u).prodMk
    measurable_snd)).ennreal_ofReal).sub (weight_measurable F hv h)

/-- The missing mass for a bounded endpoint test is paid by the
integrated deficit of the minimum Jacobian. -/
theorem arrival_defect (hv : ContDiff ℝ 1 v) (hu : u ∈ uIcc 0 h)
    (mg : Measurable g) (bound : ∀ z, g z ≤ C) :
    (∫⁻ z, g z) ≤ (∫⁻ z, g (arrival F u z) ∂flightMeasure F h) +
      C * ∫⁻ z, weightLoss F h u z := by
  let w := fun z : Point => ENNReal.ofReal (F.jacobian (z.1 + u) z.2)
  let f := fun z => g (arrival F u z)
  have mf : Measurable f := mg.comp (arrival_continuous F u).measurable
  have mw : Measurable w := ((F.continuous_jacobian hv).measurable.comp
    ((measurable_fst.add_const u).prodMk measurable_snd)).ennreal_ofReal
  have eq : (∫⁻ z, g z) = ∫⁻ z, w z * f z := by
    rw [Measure.volume_eq_prod,lintegral_prod _ (show Measurable
      (fun z => w z * f z) from mw.mul mf).aemeasurable,
      lintegral_prod_symm _ mg.aemeasurable,
      ← lintegral_add_right_eq_self (fun t => ∫⁻ x, g (x,t)) u]
    apply lintegral_congr
    intro t
    exact (F.lintegral_section hv (t+u) (fun x => g (x,t+u))).symm
  change _ ≤ (∫⁻ z, f z ∂flightMeasure F h) + _
  rw [eq,flightMeasure,lintegral_withDensity_eq_lintegral_mul _ (weight_measurable F hv h) mf,
    ← lintegral_const_mul _ (defect_measurable F hv h u),← lintegral_add_right _
      (g := fun z => C * weightLoss F h u z) (measurable_const.mul (defect_measurable F hv h u))]
  apply lintegral_mono
  intro z
  change w z * f z ≤ flightWeight F h z * f z + C * (w z - flightWeight F h z)
  have e : flightWeight F h z + (w z - flightWeight F h z) = w z :=
    add_tsub_cancel_of_le (weight_le F hu z)
  calc
    _ = (flightWeight F h z + (w z - flightWeight F h z)) * f z := by rw [e]
    _ ≤ _ := by
      rw [add_mul,mul_comm (w z - flightWeight F h z)]
      exact add_le_add le_rfl (mul_le_mul_left (bound _) _)

theorem flight_imbalance (hv : ContDiff ℝ 1 v) (h : ℝ)
    (mg : Measurable g) (bound : ∀ z, g z ≤ C) :
    (∫⁻ z, g (arrival F h z) ∂flightMeasure F h) ≤
      (∫⁻ z, g (arrival F 0 z) ∂flightMeasure F h) + C * ∫⁻ z, weightLoss F h 0 z :=
  (arrival_area F hv right_mem_uIcc mg).trans (arrival_defect F hv left_mem_uIcc mg bound)

end SquarePacking.WastedSpace.SharpWaste.Gap
