module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MovingTurns
public import SquarePacking.WastedSpace.SharpWaste.Gap.MaterialCuts
import Mathlib.Tactic.Ring

/-! # The total interior derivative on disjoint flights is bounded by the physical variation -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

theorem inner_continuous (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    (hg : ContDiff ℝ 1 g) {a b : ℝ → ℝ} (ca : Continuous a) (cb : Continuous b) :
    Continuous (fun y => innerTurns F g y (a y) (b y)) := by
  have c := F.continuous_rateLabelDerivative hv hg
  exact (c.comp (cb.prodMk continuous_id')).sub (c.comp (ca.prodMk continuous_id'))

def derivativeDensity (g : Point → ℝ) (Y : Set Point) (z : Point) :=
  Y.indicator (fun p : Point => ENNReal.ofReal |transverseDerivative g p.swap|) z.swap

theorem derivative_density (hg : ContDiff ℝ 1 g) {Y : Set Point} (my : MeasurableSet Y) :
    Measurable (derivativeDensity g Y) ∧
    (∫⁻ z, derivativeDensity g Y z) = phaseVariation g Y := by
  have m := ((continuous_transverseDerivative hg).comp continuous_swap).abs.measurable
    |>.ennreal_ofReal.indicator my
  have swap : MeasurePreserving Prod.swap (volume : Measure Point) volume :=
    Measure.measurePreserving_swap
  exact ⟨m.comp measurable_swap,(swap.lintegral_comp m).trans (lintegral_indicator my _)⟩

theorem inner_charge (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v) (hg : ContDiff ℝ 1 g)
    {y a b : ℝ} {Y : Set Point}
    (cover : ∀ t ∈ uIoc a b, (F.sectionPath y t).swap ∈ Y) :
    ENNReal.ofReal |innerTurns F g y a b| ≤ ∫⁻ t in uIoc a b,
      ENNReal.ofReal (F.jacobian t y) * derivativeDensity g Y (F.sectionPath y t) := by
  rw [inner_formula F hv hg,← Real.norm_eq_abs,
    intervalIntegral.norm_integral_eq_norm_integral_uIoc,ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply setLIntegral_mono' measurableSet_uIoc
  intro t ht
  rw [← ofReal_norm,Real.norm_eq_abs,abs_mul,abs_of_pos (F.jacobian_pos ..),
    derivativeDensity,indicator_of_mem (cover t ht),Prod.swap_swap,mul_comm,
    ENNReal.ofReal_mul (F.jacobian_pos ..).le]

/-- Initial label sets can be different on every step. Only the
pieces actually tested by the comparison need to stay inside Y. -/
theorem inner_area (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v) (hg : ContDiff ℝ 1 g)
    {I : Finset ℕ} {a b : ℕ → ℝ → ℝ}
    (ca : ∀ i, Continuous (a i)) (cb : ∀ i, Continuous (b i))
    (ord : ∀ y, SeparatedSteps I (fun i => a i y) (fun i => b i y))
    {X : ℕ → Set ℝ} (mx : ∀ i ∈ I, MeasurableSet (X i)) {Y : Set Point} (my : MeasurableSet Y)
    (cover : ∀ i ∈ I, ∀ y ∈ X i, ∀ t ∈ uIoc (a i y) (b i y), (F.sectionPath y t).swap ∈ Y) :
    (∑ i ∈ I, ∫⁻ y in X i, ENNReal.ofReal |innerTurns F g y (a i y) (b i y)|) ≤
      phaseVariation g Y := by
  let f := fun i y => ENNReal.ofReal |innerTurns F g y (a i y) (b i y)|
  have mf (i) := (inner_continuous F hv hg (ca i) (cb i)).abs.measurable.ennreal_ofReal
  have eq : (∑ i ∈ I, ∫⁻ y in X i, f i y) =
      ∫⁻ y, ∑ i ∈ I, (X i).indicator (f i) y := by
    rw [lintegral_finsetSum I (fun i hi => (mf i).indicator (mx i hi))]
    exact Finset.sum_congr rfl fun i hi => (lintegral_indicator (mx i hi) _).symm
  obtain ⟨m,cost⟩ := derivative_density hg my
  apply eq.trans_le
  apply le_trans _ ((F.lintegral_weightedCost hv m).trans cost).le
  apply lintegral_mono
  intro y
  apply le_trans _ ((ord y).incoming volume (fun t =>
    ENNReal.ofReal (F.jacobian t y) * derivativeDensity g Y (F.sectionPath y t)))
  apply Finset.sum_le_sum
  intro i hi
  by_cases hy : y ∈ X i
  · rw [indicator_of_mem hy]
    exact inner_charge F hv hg (cover i hi y hy)
  rw [indicator_of_notMem hy]
  exact zero_le

end SquarePacking.WastedSpace.SharpWaste.Gap
