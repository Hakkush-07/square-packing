module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightLocal
public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightBuffer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variable displacements in the fixed flight measure
 -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval
variable {ι : Type} {tile : ι → UnitSquare} {δ s : ℝ} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) s}
    {α : Type*} [Fintype α] {T : α → Tube tile δ} {U : α → Work}
    {long : α → Bool} {μ : α → Measure ℝ} {p b : ℝ}

/-- Each starting point can choose its own displacement within w of
the nominal displacement. The measure stays fixed at the nominal time. -/
def Timing (d : TransportDirection) {v : Point → ℝ} (F : TransverseFlow v s)
    (Z : Point → ℝ) (ν : Measure Point) (C : ℝ) :=
  (∀ z, Z z ∈ Icc 0 C) ∧ ∀ h w : ℝ, 0 ≤ w → ∀ a : Point → ℝ, (∀ z, |a z - h| ≤ w) →
    (∫⁻ z, ENNReal.ofReal |Z (endpoint d F (a z) z) - Z (endpoint d F h z)|
      ∂flightMeasure F h) ≤
      ENNReal.ofReal (2 * w) * ν univ +
        ENNReal.ofReal C * (ENNReal.ofReal (2 * w) * ∫⁻ t, lineFlux v t)

/-- Use the length-2w flight centered at the nominal endpoint for
both readings and pay the change of weight once. -/
theorem restart_timing (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (sep : 2 * b < p)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (fin : ∀ i, SFinite ((T i).withEnds (U i) (μ i))) :
    Timing d F (restartField T U long d p b) (movingMeasure T U long μ d) (p - 2 * b) := by
  let Z := restartField T U long d p b
  have bound (z) : Z z ∈ Icc 0 (p - 2 * b) :=
    ⟨mul_nonneg (sub_nonneg.mpr sep.le) (le_min zero_le_one (le_max_left ..)),
      mul_le_of_le_one_right (sub_nonneg.mpr sep.le) (min_le_left ..)⟩
  refine ⟨bound,?_⟩
  intro h w nw a ha
  let g := fun z => ENNReal.ofReal |Z (endpoint d F (a z) z) - Z (endpoint d F h z)|
  have le (z) : g z ≤ ENNReal.ofReal (p - 2 * b) := by
    have x := bound (endpoint d F (a z) z)
    have y := bound (endpoint d F h z)
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [x.1,y.2],by linarith [x.2,y.1]⟩)
  have mid : w ∈ uIcc (0 : ℝ) (2 * w) := mem_uIcc.mpr (.inl ⟨nw,by linarith⟩)
  apply (flight_buffer F hv h nw le).trans
  conv_rhs => rw [← abs_of_nonneg (show 0 ≤ 2 * w by positivity)]
  refine add_le_add ?_ (mul_le_mul_right (weight_loss F hv mid) _)
  rw [← compl_empty]
  apply subflight_bound hv sep law fin MeasurableSet.empty
  intro z
  let u := z + (w - h,0)
  have m : u.1 + a u ∈ uIcc z.1 (z.1 + 2 * w) := by
    have e := abs_le.mp (ha u)
    change z.1 + (w - h) + a u ∈ _
    exact mem_uIcc.mpr (.inl ⟨by linarith,by linarith⟩)
  have n : u.1 + h ∈ uIcc z.1 (z.1 + 2 * w) := by
    change z.1 + (w - h) + h ∈ _
    exact mem_uIcc.mpr (.inl ⟨by linarith,by linarith⟩)
  refine .inr ⟨_,m,_,n,fun _ _ e => e.elim,?_⟩
  simp only [g,Z,endpoint,arrival,subflightError,u,Prod.fst_add,Prod.snd_add,add_zero]
  exact le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
