module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TimeCuts
public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightMiss
import Mathlib.Tactic.Linarith

/-! # Variation of a restarted field across arbitrarily spaced observations -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans
open scoped Interval

variable {ι : Type} {tile : ι → UnitSquare} {δ s : ℝ} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) s}
    {α : Type*} [Fintype α] {T : α → Tube tile δ} {U : α → Work}
    {long : α → Bool} {μ : α → Measure ℝ} {p b : ℝ}
    {A : Set Point} {I : Finset ℕ}

/-- Physical cost from a single entering label, with the singular time
measure unchanged. -/
def alongLabel {v : Point → ℝ} (F : TransverseFlow v s)
    (ν : Measure ℝ) (g : Point → ℝ≥0∞) (y : ℝ) :=
  ∫⁻ t, ENNReal.ofReal (F.jacobian t y) * g (F.position t y,t) ∂ν

theorem along_label {v : Point → ℝ} {F : TransverseFlow v s} (hv : ContDiff ℝ 1 v)
    {ν : Measure ℝ} [SFinite ν] {g : Point → ℝ≥0∞} (mg : Measurable g) :
    Measurable (alongLabel F ν g) ∧
    (∫⁻ y, alongLabel F ν g y) = ∫⁻ t, ∫⁻ x, g (x,t) ∂volume ∂ν := by
  let f := fun y t => ENNReal.ofReal (F.jacobian t y) * g (F.position t y,t)
  have m : Measurable (Function.uncurry f) :=
    ((F.continuous_jacobian hv).measurable.comp measurable_swap).ennreal_ofReal.mul
      (mg.comp ((F.continuous_position.measurable.comp measurable_swap).prodMk measurable_snd))
  refine ⟨m.lintegral_prod_right,?_⟩
  unfold alongLabel
  rw [lintegral_lintegral_swap (f := f) m.aemeasurable]
  exact lintegral_congr fun t => F.lintegral_section hv t (fun x => g (x,t))

theorem piece_partition (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ}
    (ax : Q.d = d) (law : TimeMeasure (Q.value R) R.first R.last ν)
    {a u : ℕ → ℝ} (h : SeparatedSteps I a u) (y : ℝ) (c : ℕ → ℝ≥0∞)
    (le : ∀ i ∈ I, ∀ t ∈ uIcc (a i) (u i), c i ≤ ENNReal.ofReal (F.jacobian t y))
    (miss : ∀ i ∈ I, c i ≠ 0 → ∀ t ∈ uIcc (a i) (u i), d.physical (F.position t y, t) ∉ A) :
    (∑ i ∈ I, c i * ENNReal.ofReal |pieceAt Q R (F.position (a i) y,a i) -
        pieceAt Q R (F.position (u i) y,u i)|) ≤
      alongLabel F (Q.withEnds R ν) ((stripOutside Q A).indicator fun _ => 1) y := by
  have mem := same_strip hv ax F y 0
  by_cases live : F.position 0 y ∈ strip Q 0
  · have on (t) := (mem t).mpr live
    simp only [pieceAt,indicator_of_mem (on _)]
    apply trace_partition law h
    intro i hi t ht
    by_cases zero : c i = 0
    · rw [zero]
      exact zero_le
    have m : (F.position t y,t) ∈ stripOutside Q A :=
      ⟨on t,by rw [ax]; exact miss i hi zero t ht⟩
    rw [indicator_of_mem m,mul_one]
    exact le i hi t ht
  have off (t) := mt (mem t).mp live
  simp [pieceAt,off]

def materialChange {v : Point → ℝ} (d : TransportDirection) (F : TransverseFlow v s)
    (Z : Point → ℝ) (y a u : ℝ) :=
  ENNReal.ofReal |Z (d.physical (F.position a y,a)) - Z (d.physical (F.position u y,u))|

/-- The times and the chosen portions can depend on the trajectory.
Gaps cost one change each. We pay each physical charge at most once. -/
theorem restart_partition (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (sep : 2 * b < p)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (fin : ∀ i, SFinite ((T i).withEnds (U i) (μ i)))
    (ma : MeasurableSet A) {a u : ℝ → ℕ → ℝ} (h : ∀ y, SeparatedSteps I (a y) (u y))
    (c : ℝ → ℕ → ℝ≥0∞)
    (le : ∀ y, ∀ i ∈ I, ∀ t ∈ uIcc (a y i) (u y i), c y i ≤ ENNReal.ofReal (F.jacobian t y))
    (miss : ∀ y, ∀ i ∈ I, c y i ≠ 0 → ∀ t ∈ uIcc (a y i) (u y i),
      d.physical (F.position t y, t) ∉ A) :
    (∫⁻ y, ∑ i ∈ I, c y i * materialChange d F (restartField T U long d p b)
      y (a y i) (u y i)) ≤ movingMeasure T U long μ d Aᶜ := by
  let g := fun j => (stripOutside (T j) A).indicator (fun _ => (1 : ℝ≥0∞))
  let B := fun j => alongLabel F ((T j).withEnds (U j) (μ j)) (g j)
  have m (j) : Measurable (g j) := measurable_const.indicator (stripOutside_measurable _ ma)
  have charge (j) : Measurable (B j) ∧
      (∫⁻ y, B j y) = (T j).physicalMass (U j) (μ j) Aᶜ := by
    let := fin j
    rw [← stripOutside_total _ _ _ ma]
    exact along_label hv (m j)
  apply le_trans (b := ∫⁻ y, ∑ j ∈ shortSet T long d, B j y)
  · apply lintegral_mono
    intro y
    apply le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_right (restart_comparison (d := d) (T := T) (long := long) (U := U) sep
        (F.position (a y i) y,a y i) (F.position (u y i) y,u y i)) (c y i))
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j hj => piece_partition hv (mem_short.mp hj).1 (law j)
      (h y) y (c y) (le y) (miss y)
  rw [lintegral_finsetSum _ (fun j _ => (charge j).1),← short_mass]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => (charge j).2)

end SquarePacking.WastedSpace.SharpWaste.Gap
