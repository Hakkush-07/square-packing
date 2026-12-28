module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClippedSection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total change of a clipped average from moving the two offsets -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

theorem shifted_density (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ≥0∞}
    (mf : Measurable f) {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ᵐ t ∂μ, x + t ∈ X) :
    (∫⁻ x in A, ∫⁻ t, f (x + t) ∂μ) ≤ ∫⁻ x in X, f x := by
  let h := X.indicator f
  have m : Measurable (Function.uncurry fun x t : ℝ => h (x + t)) :=
    (mf.indicator mx).comp (measurable_fst.add measurable_snd)
  have cost : (∫⁻ x, ∫⁻ t, h (x + t) ∂μ) = ∫⁻ x in X, f x := by
    rw [lintegral_lintegral_swap m.aemeasurable]
    simp_rw [lintegral_add_right_eq_self h]
    rw [lintegral_const,measure_univ,mul_one,lintegral_indicator mx]
  apply le_trans _ ((setLIntegral_le_lintegral A _).trans_eq cost)
  apply setLIntegral_mono' ma
  intro x hx
  exact lintegral_mono_ae ((padded x hx).mono fun _ hmem => (indicator_of_mem hmem f).ge)

theorem offset_mem {l : ℝ} : ∀ᵐ z ∂offsets l, z ∈ Icc (0 : ℝ) l :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (ENNReal.ofReal l)⁻¹

def offsetError (D : ℝ → ℂ) (T : ℝ → ℝ) (d l x : ℝ) :=
  ENNReal.ofReal |clippedMean D (offsetPairs l) d (T x) -
    clippedMean (D ∘ T) (offsetPairs l) d x|

theorem offset_error {l : ℝ} (pl : 0 < l) {D : ℝ → ℂ} (md : Measurable D)
    (unit : ∀ x, ‖D x‖ = 1) {T j : ℝ → ℝ} (dT : ∀ t, HasDerivAt T (j t) t)
    (cj : Continuous j) (pj : ∀ t, 0 < j t) (d : ℝ)
    {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X) :
    (∫⁻ x in A, offsetError D T d l x) ≤ 8 * ∫⁻ x in X, ENNReal.ofReal |j x - 1| := by
  let := offsets_probability pl
  have m := (cj.sub (continuous_const (y := 1))).abs.measurable.ennreal_ofReal
  apply le_trans _ (mul_le_mul_right (shifted_density (offsets l) m ma mx (fun x hx =>
    offset_mem.mono (padded x hx))) _)
  rw [← lintegral_const_mul' _ _ (by norm_num : (8 : ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono
  intro x
  have cut (a b : ℝ) : |min d a - min d b| ≤ |a - b| := by
    simpa using abs_min_sub_min_le_max d a d b
  apply (ENNReal.ofReal_le_ofReal ((cut _ _).trans (pair_motion pl dT cj pj md unit x))).trans
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  apply mul_le_mul_right
  apply (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
  rw [← Real.norm_eq_abs,ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  exact lintegral_mono fun t => by rw [← ofReal_norm,Real.norm_eq_abs,abs_abs,Pi.sub_apply]

theorem offset_budget (h : TransversePair F G) {M : ℝ} (slow : ∀ z, |w z| ≤ M)
    {I : Finset ℕ} {a b : ℕ → ℝ} (ord : SeparatedSteps I a b)
    {l : ℝ} (pl : 0 < l) (d : ℝ)
    {D : ℕ → ℝ → ℂ} (md : ∀ i ∈ I, Measurable (D i)) (unit : ∀ i ∈ I, ∀ x, ‖D i x‖ = 1)
    {A X : ℕ → Set ℝ} (ma : ∀ i ∈ I, MeasurableSet (A i)) (mx : ∀ i ∈ I, MeasurableSet (X i))
    (padded : ∀ i ∈ I, ∀ x ∈ A i, ∀ t ∈ Icc 0 l, x + t ∈ X i) :
    (∑ i ∈ I, ∫⁻ x in A i, offsetError (D i) (carryX F G (a i) (b i)) d l x) ≤
      8 * (ENNReal.ofReal (2 * M ^ 2) * (∑ i ∈ I, volume (X i)) + ∫⁻ t, lineFlux v t) := by
  apply le_trans _ (mul_le_mul_right (distortion_budget h slow ord mx) _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have cj : Continuous (carryRate F G (a i) (b i)) :=
    ((h.speed_continuous _).comp (h.crossing_continuous _)).mul (h.rate_continuous _)
  exact offset_error pl (md i hi) (unit i hi) (h.carry_derivative _ _) cj
    (carry_positive _ _ _ _) d (ma i hi) (mx i hi) (padded i hi)

end SquarePacking.WastedSpace.SharpWaste.Gap
