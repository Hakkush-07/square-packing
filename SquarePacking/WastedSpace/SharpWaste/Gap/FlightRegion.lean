module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ZeroFlight
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localization in an enlarged physical region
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

/-- Both endpoints are within |h| of any visited point in the product
metric, since the transverse speed is at most one. -/
theorem endpoint_near {v : Point → ℝ} (G : TransverseFlow v s)
    (speed : ∀ z, |v z| ≤ 1) (z : Point) {t : ℝ}
    (ht : t ∈ uIcc z.1 (z.1 + h)) (inside : d.physical (G.position t z.2, t) ∈ A) :
    endpoint d G 0 z ∈ Metric.cthickening |h| A ∧ endpoint d G h z ∈ Metric.cthickening |h| A := by
  have close (a : ℝ) (ha : |z.1 + a - t| ≤ |h|) :
      endpoint d G a z ∈ Metric.cthickening |h| A := by
    apply Metric.mem_cthickening_of_dist_le _ _ _ _ inside
    have bound := (G.lipschitz_trajectory (L := 1) (fun p => by
      simpa [Real.norm_eq_abs] using speed p) z.2).dist_le_mul (z.1 + a) t
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at bound
    rw [endpoint,d.physical.isometry.dist_eq,arrival,Prod.dist_eq]
    exact max_le (by simpa only [Real.dist_eq] using bound.trans ha) (by rwa [Real.dist_eq])
  constructor <;> apply close <;> rw [abs_le] <;>
    rcases mem_uIcc.mp ht with w|w <;> constructor <;>
    linarith [w.1,w.2,le_abs_self h,neg_le_abs h]

/-- The physical variation measure and all finite differences of one
field. Only the lower estimate on the difference is needed to localize. -/
def Localizes (d : TransportDirection) {v : Point → ℝ} (F : TransverseFlow v s)
    (Z : Point → ℝ) (ν : Measure Point) (C : ℝ) :=
  Measurable Z ∧ Timing d F Z ν C ∧ ∀ h : ℝ, let I := ∫⁻ z, flightError d F h Z z ∂flightMeasure F h
    ((I ≤ ENNReal.ofReal |h| * ν univ ∧
      ∀ A hit : Set Point, MeasurableSet A → Visits d F h A hit →
        (∫⁻ z, hitᶜ.indicator (flightError d F h Z) z ∂flightMeasure F h) ≤
          ENNReal.ofReal |h| * ν Aᶜ) ∧
      ∀ A : Set Point, MeasurableSet A → (∀ z ∈ Metric.thickening 1 A, Z z = 0) →
        I ≤ ENNReal.ofReal |h| * ν Aᶜ) ∧
    ∀ loss : ℝ≥0∞, ENNReal.ofReal |h| * ν univ ≤ I + loss →
    ∀ A : Set Point, MeasurableSet A → ∀ base : ℝ,
      ENNReal.ofReal |h| * ν A ≤
        2 * (∫⁻ z in Metric.cthickening |h| A, ENNReal.ofReal |Z z - base|) + loss

theorem restart_region (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (speed : ∀ z, |d.sectionVelocity (capVelocity tile δ) z| ≤ 1)
    (mz : Measurable (restartField T U long d p b)) (sep : 2 * b < p)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (fin : ∀ i, SFinite ((T i).withEnds (U i) (μ i)))
    (total : movingMeasure T U long μ d univ ≠ ∞) :
    Localizes d F (restartField T U long d p b) (movingMeasure T U long μ d) (p - 2 * b) := by
  refine ⟨mz,restart_timing hv sep law fin,fun h =>
    ⟨⟨⟨restart_upper hv sep law fin h,fun _ _ => restart_miss hv sep law fin⟩,
      fun _ => restart_away hv sep law fin⟩,?_⟩⟩
  intro loss sat A ma base
  let hit := {z : Point | ∃ t ∈ uIcc z.1 (z.1 + h), d.physical (F.position t z.2,t) ∈ A}
  have cover : Visits d F h A hit := fun _ t ht m => ⟨t,ht,m⟩
  apply restart_local hv mz sep base law fin total ma Metric.isClosed_cthickening.measurableSet
    cover _ sat
  rintro z ⟨t,ht,m⟩
  exact endpoint_near F speed z ht m

end SquarePacking.WastedSpace.SharpWaste.Gap
