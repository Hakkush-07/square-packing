module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightMiss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localization of the physical variation of the restarted fields
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval
variable {ι : Type} {tile : ι → UnitSquare} {δ s h : ℝ} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) s}
    {A hit : Set Point}
    {α : Type*} [Fintype α] {T : α → Tube tile δ} {U : α → Work}
    {long : α → Bool} {μ : α → Measure ℝ} {p b : ℝ}

theorem endpoint_continuous (d : TransportDirection) {v : Point → ℝ} (F : TransverseFlow v s)
    (u : ℝ) : Continuous (endpoint d F u) :=
  d.physical.continuous.comp (arrival_continuous F u)

theorem endpoint_marginal (d : TransportDirection) {v : Point → ℝ} (F : TransverseFlow v s)
    (hv : ContDiff ℝ 1 v) {u : ℝ} (hu : u ∈ uIcc 0 h) :
    (flightMeasure F h).map (endpoint d F u) ≤ volume := by
  refine Measure.le_iff.mpr fun X mx => ?_
  rw [Measure.map_apply (endpoint_continuous d F u).measurable mx,
    ← d.volume_preimage_physical X]
  have le := (flight_marginal F hv hu) (d.physical ⁻¹' X)
  rwa [Measure.map_apply (arrival_continuous F u).measurable
    (mx.preimage d.physical.continuous.measurable)] at le

theorem restart_measurable {K : ℝ}
    (pieces : Pieces (shortSet T long d) T U d K) :
    Measurable (restartField T U long d p b) := by
  have m : Measurable (fun z => comparisonField T U long d
      (d.physical.symm z).2 (d.physical.symm z).1) :=
    pieces.measurable.comp (measurable_swap.comp d.physical.symm.continuous.measurable)
  exact measurable_const.mul (measurable_const.min (measurable_const.max
    ((m.sub_const b).div_const (p - 2 * b))))

/-- The total physical variation bounds every finite-distance test
without an extra cost for nonconstant leaf spacing. -/
theorem restart_upper (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (sep : 2 * b < p)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (fin : ∀ i, SFinite ((T i).withEnds (U i) (μ i))) (h : ℝ) :
    (∫⁻ z, flightError d F h (restartField T U long d p b) z ∂flightMeasure F h) ≤
      ENNReal.ofReal |h| * movingMeasure T U long μ d univ := by
  have cover : Visits d F h ∅ ∅ := fun _ _ _ m => m.elim
  simpa only [compl_empty,indicator_univ] using
    restart_miss hv sep law fin MeasurableSet.empty cover

/-- Local payment from saturation, in physical coordinates. The test
can use a union of regions with the same reference value. -/
theorem restart_local {B : Set Point} {loss : ℝ≥0∞}
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (mz : Measurable (restartField T U long d p b))
    (sep : 2 * b < p) (base : ℝ)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (fin : ∀ i, SFinite ((T i).withEnds (U i) (μ i)))
    (total : movingMeasure T U long μ d univ ≠ ∞)
    (ma : MeasurableSet A) (mb : MeasurableSet B) (cover : Visits d F h A hit)
    (ends : ∀ z ∈ hit, endpoint d F 0 z ∈ B ∧ endpoint d F h z ∈ B)
    (sat : ENNReal.ofReal |h| * movingMeasure T U long μ d univ ≤
      (∫⁻ z, flightError d F h (restartField T U long d p b) z ∂flightMeasure F h) + loss) :
    ENNReal.ofReal |h| * movingMeasure T U long μ d A ≤
      2 * (∫⁻ z in B, ENNReal.ofReal |restartField T U long d p b z - base|) + loss := by
  have : IsFiniteMeasure (movingMeasure T U long μ d) := ⟨total.lt_top⟩
  exact localized_variation (flightMeasure F h) volume (movingMeasure T U long μ d)
    _ _ (endpoint_continuous d F 0).measurable (endpoint_continuous d F h).measurable
    (endpoint_marginal d F hv left_mem_uIcc) (endpoint_marginal d F hv right_mem_uIcc)
    _ mz base A B ma mb hit ends _ loss ENNReal.ofReal_ne_top sat
    (restart_miss hv sep law fin ma cover)

end SquarePacking.WastedSpace.SharpWaste.Gap
