module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightStrip
public import SquarePacking.WastedSpace.SharpWaste.Gap.Agreement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local variation bound for the restarted comparison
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

/-- Scale the truncated comparison by the actual cost of a transition.
Use physical coordinates so that the original moving measure applies. -/
def restartField (T : α → Tube tile δ) (U : α → Work) (long : α → Bool)
    (d : TransportDirection) (p b : ℝ) (z : Point) :=
  let w := d.physical.symm z
  (p - 2 * b) * truncate p b (comparisonField T U long d w.2 w.1)

def endpoint (d : TransportDirection) {v : Point → ℝ} (F : TransverseFlow v s)
    (u : ℝ) (z : Point) : Point := d.physical (arrival F u z)

def flightError {v : Point → ℝ} (d : TransportDirection) (F : TransverseFlow v s)
    (h : ℝ) (Z : Point → ℝ) (z : Point) :=
  ENNReal.ofReal |Z (endpoint d F h z) - Z (endpoint d F 0 z)|

theorem restart_comparison (sep : 2 * b < p) (z w : Point) :
    ENNReal.ofReal |restartField T U long d p b (d.physical z) -
      restartField T U long d p b (d.physical w)| ≤
    ∑ i ∈ shortSet T long d, ENNReal.ofReal
      |pieceAt (T i) (U i) z - pieceAt (T i) (U i) w| := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
  unfold restartField
  simp only [LinearIsometryEquiv.symm_apply_apply,← mul_sub,abs_mul,abs_of_pos (sub_pos.mpr sep)]
  apply ENNReal.ofReal_le_ofReal
  apply (truncate_variation sep _ _).trans
  unfold comparisonField field
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs ..

def subflightError (d : TransportDirection) {v : Point → ℝ} (F : TransverseFlow v s)
    (Z : Point → ℝ) (a b : Point → ℝ) (z : Point) :=
  ENNReal.ofReal |Z (d.physical (F.position (a z) z.2,a z)) -
    Z (d.physical (F.position (b z) z.2,b z))|

theorem subflight_bound (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (sep : 2 * b < p)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (fin : ∀ i, SFinite ((T i).withEnds (U i) (μ i)))
    (ma : MeasurableSet A)
    (e : Point → ℝ≥0∞) (small : ∀ z : Point, e z = 0 ∨
      ∃ a ∈ uIcc z.1 (z.1 + h), ∃ c ∈ uIcc z.1 (z.1 + h),
      (∀ t ∈ uIcc c a, d.physical (F.position t z.2, t) ∉ A) ∧
        e z ≤ subflightError d F (restartField T U long d p b) (fun _ => a) (fun _ => c) z) :
    (∫⁻ z, e z ∂flightMeasure F h) ≤ ENNReal.ofReal |h| * movingMeasure T U long μ d Aᶜ := by
  let g := fun i => (stripOutside (T i) A).indicator (fun _ => (1 : ℝ≥0∞))
  let G := fun i => flightBill F ((T i).withEnds (U i) (μ i)) (g i) h
  have mg (i) : Measurable (g i) := measurable_const.indicator (stripOutside_measurable _ ma)
  have m (i) : Measurable (G i) := by
    let := fin i
    exact bill_measurable F hv (mg i) h
  have lim (i) : (∫⁻ z, G i z) = ENNReal.ofReal |h| * (T i).physicalMass (U i) (μ i) Aᶜ := by
    let := fin i
    rw [← stripOutside_total _ _ _ ma]
    exact bill_integral F hv (mg i) h
  apply (lintegral_withDensity_le_lintegral_mul volume (weight_measurable F hv h) _).trans
  apply le_trans (b := ∫⁻ z, ∑ i ∈ shortSet T long d, G i z)
  · apply lintegral_mono
    intro z
    rw [Pi.mul_apply]
    rcases small z with zero | ⟨a,ha,c,hc,miss,le⟩
    · rw [zero,mul_zero]
      exact zero_le
    apply (mul_le_mul_right le _).trans
    apply (mul_le_mul_right (restart_comparison (d := d) (T := T) (long := long) (U := U)
      sep (F.position a z.2,a) (F.position c z.2,c)) _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact piece_subflight hv (mem_short.mp hi).1 (law i) ha hc miss
  rw [lintegral_finsetSum _ (fun i _ => m i),← short_mass,Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => lim i)

/-- Differences on subsegments of paths avoiding A are charged only to
the existing moving measure off A. There is no measurability assumption
on the family of paths meeting A. -/
theorem subflight_miss (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (sep : 2 * b < p)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (fin : ∀ i, SFinite ((T i).withEnds (U i) (μ i)))
    (ma : MeasurableSet A) (cover : Visits d F h A hit) {a c : Point → ℝ}
    (ha : ∀ z, a z ∈ uIcc z.1 (z.1 + h)) (hc : ∀ z, c z ∈ uIcc z.1 (z.1 + h)) :
    (∫⁻ z, hitᶜ.indicator (subflightError d F (restartField T U long d p b) a c) z
      ∂flightMeasure F h) ≤ ENNReal.ofReal |h| * movingMeasure T U long μ d Aᶜ := by
  apply subflight_bound hv sep law fin ma
  intro z
  by_cases mem : z ∈ hit
  · exact Or.inl (indicator_of_notMem (show z ∉ hitᶜ from not_not.mpr mem) _)
  refine Or.inr ⟨a z,ha z,c z,hc z,fun t ht h => mem (cover z t
    (uIcc_subset_Icc (hc z) (ha z) ht) h),?_⟩
  rw [indicator_of_mem (show z ∈ hitᶜ from mem)]
  exact le_rfl

theorem restart_miss (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (sep : 2 * b < p)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (fin : ∀ i, SFinite ((T i).withEnds (U i) (μ i)))
    (ma : MeasurableSet A) (cover : Visits d F h A hit) :
    (∫⁻ z, hitᶜ.indicator (flightError d F h (restartField T U long d p b)) z
      ∂flightMeasure F h) ≤ ENNReal.ofReal |h| * movingMeasure T U long μ d Aᶜ := by
  exact subflight_miss hv sep law fin ma cover (a := fun z => z.1 + h)
    (c := fun z => z.1 + 0) (fun _ => right_mem_uIcc)
    (fun _ => by rw [add_zero]; exact left_mem_uIcc)

end SquarePacking.WastedSpace.SharpWaste.Gap
