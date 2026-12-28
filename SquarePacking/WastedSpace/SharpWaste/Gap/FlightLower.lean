module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A lower bound for physical flights from a single section
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans Real

variable {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s)

/-- Total distortion along a label. This will be charged only once per
label, after taking a lower bound on the whole time integral. -/
def labelFlux (b : ℝ) := ∫⁻ t, density F t b

set_option maxHeartbeats 600000 in
-- Switching the order of integration also changes from label to physical coordinates.
theorem label_flux (hv : ContDiff ℝ 1 v) :
    Measurable (labelFlux F) ∧ (∫⁻ b, labelFlux F b) = ∫⁻ t, lineFlux v t := by
  have md : Measurable (Function.uncurry (density F)) :=
    (F.continuous_jacobian hv).measurable.ennreal_ofReal.mul
      (((continuous_transverseDerivative hv).comp
        (F.continuous_position.prodMk continuous_fst)).abs.measurable.ennreal_ofReal)
  have sw : Measurable (Function.uncurry (fun b t => density F t b)) := md.comp measurable_swap
  refine ⟨sw.lintegral_prod_right,?_⟩
  unfold labelFlux
  rw [lintegral_lintegral_swap (f := fun b t => density F t b) sw.aemeasurable]
  apply lintegral_congr
  intro t
  exact F.lintegral_section hv t (fun x => ENNReal.ofReal |transverseDerivative v (x,t)|)

/-- Compare to the Jacobian at the selected cut directly. Both the cut
and the entire flight may be anywhere on the same trajectory. -/
theorem cut_weight (hv : ContDiff ℝ 1 v) (h y t b : ℝ) :
    ENNReal.ofReal (F.jacobian y b) - labelFlux F b ≤ flightWeight F h (t,b) := by
  apply le_iInf
  intro k
  let u := t + k.val
  have jac (a : ℝ) : 0 ≤ F.jacobian a b := (F.jacobian_pos ..).le
  let f := fun a => transverseDerivative v (F.position a b,a) * F.jacobian a b
  have cont : Continuous f :=
    ((continuous_transverseDerivative hv).comp
      ((F.continuous_trajectory b).prodMk continuous_id)).mul
      ((F.continuous_jacobian hv).comp (continuous_id.prodMk continuous_const))
  change _ ≤ ENNReal.ofReal (F.jacobian u b)
  rw [tsub_le_iff_left,← tsub_le_iff_right,← ENNReal.ofReal_sub _ (jac _)]
  apply (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
  apply (Spans.displacement cont (fun a => F.hasDerivAt_jacobian_time hv a b) u y).trans
  apply le_trans (setLIntegral_le_lintegral _ _)
  apply le_of_eq
  apply lintegral_congr
  intro a
  dsimp only [f,density]
  rw [abs_mul,abs_of_pos (F.jacobian_pos a b),mul_comm,ENNReal.ofReal_mul (jac _)]

/-- A lower bound per path in sample coordinates gives a physical
finite-difference bound. The area loss in the sample is at most the
total flux, independent of the path length and of the cut. -/
theorem flight_lower (hv : ContDiff ℝ 1 v) {h y : ℝ} {A : Set ℝ} (ma : MeasurableSet A)
    {g : Point → ℝ≥0∞} (mg : Measurable g) {C : ℝ≥0∞}
    (bound : ∀ x ∈ A, C ≤ ∫⁻ t, g (t, F.label (x, y))) :
    C * (volume A - ∫⁻ t, lineFlux v t) ≤ ∫⁻ z, g z ∂flightMeasure F h := by
  let m := fun b => ENNReal.ofReal (F.jacobian y b) - labelFlux F b
  let X := F.position y ⁻¹' A
  have mx : MeasurableSet X :=
    (F.continuous_position.comp (continuous_const.prodMk continuous_id')).measurable ma
  obtain ⟨mf,flux⟩ := label_flux F hv
  have mm : Measurable m := (((F.continuous_jacobian hv).comp
    (continuous_const.prodMk continuous_id')).measurable.ennreal_ofReal).sub mf
  have pull : volume A - (∫⁻ t, lineFlux v t) ≤ ∫⁻ b in X, m b := by
    rw [tsub_le_iff_right,← flux,← lintegral_indicator mx,← lintegral_add_right _ mf]
    have eq := F.lintegral_section hv y (A.indicator (fun _ => (1 : ℝ≥0∞)))
    rw [lintegral_indicator ma,setLIntegral_const,one_mul] at eq
    rw [← eq]
    apply lintegral_mono
    intro b
    dsimp only
    by_cases a : F.position y b ∈ A
    · rw [indicator_of_mem a,mul_one,indicator_of_mem (show b ∈ X from a)]
      exact le_tsub_add ..
    rw [indicator_of_notMem a,mul_zero]
    exact zero_le
  apply (mul_le_mul_right pull C).trans
  rw [flightMeasure,lintegral_withDensity_eq_lintegral_mul _ (weight_measurable F hv h) mg,
    Measure.volume_eq_prod,lintegral_prod_symm _ ((weight_measurable F hv h).mul mg).aemeasurable,
    ← lintegral_const_mul _ mm]
  apply le_trans _ (setLIntegral_le_lintegral X _)
  apply setLIntegral_mono' mx
  intro b hb
  have on := bound _ (show F.position y b ∈ A from hb)
  rw [F.label_position] at on
  apply (mul_le_mul_left on (m b)).trans
  rw [mul_comm,← lintegral_const_mul _ (show Measurable (fun t => g (t,b)) from
    mg.comp (measurable_id'.prodMk measurable_const))]
  exact lintegral_mono fun t => mul_le_mul_left (cut_weight F hv h y t b) _

end SquarePacking.WastedSpace.SharpWaste.Gap
