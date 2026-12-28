module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ZeroPath
public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightTime

/-! # Charging a finite difference away from a zero region -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Interval

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans

variable {ι : Type} {tile : ι → UnitSquare} {δ s h : ℝ} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) s}
    {A : Set Point} {α : Type*} [Fintype α] {T : α → Tube tile δ} {U : α → Work}
    {long : α → Bool} {μ : α → Measure ℝ} {p b : ℝ}

/-- The reserve is tested with the truncated field. No vanishing of the
untruncated profiles or of their variation measures is assumed. -/
theorem restart_away (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (sep : 2 * b < p)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (fin : ∀ i, SFinite ((T i).withEnds (U i) (μ i)))
    (ma : MeasurableSet A)
    (zero : ∀ z ∈ Metric.thickening 1 A, restartField T U long d p b z = 0) :
    (∫⁻ z, flightError d F h (restartField T U long d p b) z ∂flightMeasure F h) ≤
      ENNReal.ofReal |h| * movingMeasure T U long μ d Aᶜ := by
  apply subflight_bound hv sep law fin ma
  intro z
  let P := fun t => d.physical (F.position t z.2,t)
  have cont : Continuous P :=
    d.physical.continuous.comp ((F.continuous_trajectory _).prodMk continuous_id)
  let G := restartField T U long d p b
  have nn (x) : 0 ≤ G x :=
    mul_nonneg (sub_nonneg.mpr sep.le) (le_min zero_le_one (le_max_left ..))
  have eq : flightError d F h G z =
      ENNReal.ofReal |G (P z.1) - G (P (z.1 + h))| := by
    rw [flightError,abs_sub_comm]
    simp only [endpoint,arrival,add_zero,P]
  change flightError d F h G z = 0 ∨ _
  rw [eq]
  rcases zero_path cont nn zero z.1 (z.1 + h) with same | ⟨v,hv',u,hu,miss,le⟩
  · exact Or.inl (by rw [same,sub_self,abs_zero,ENNReal.ofReal_zero])
  exact Or.inr ⟨v,hv',u,hu,miss,ENNReal.ofReal_le_ofReal le⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
