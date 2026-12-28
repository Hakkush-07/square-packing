module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClippedStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the three transport errors on a family of leaves -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

open Real

/-- On stable flights, push the residual back from the entering
labels to the starting abscissas. -/
theorem entering_residual (h : TransversePair F G) (a : ℝ)
    {X : Set ℝ} (mx : MeasurableSet X)
    (stable : ∀ x ∈ X, F.jacobian (G.position x a) (crossingLabel G F a x) ≤ 2)
    (E : ℝ → ℝ≥0∞) :
    (∫⁻ x in X, E (crossingLabel G F a x)) ≤ 2 * ∫⁻ y, E y := by
  apply le_trans _ (mul_le_mul_right (setLIntegral_le_lintegral (crossingLabel G F a '' X) _) _)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := crossingRate G F a) mx
    (fun x _ => (crossing_derivative G F h.smooth h.normal a x).hasDerivWithinAt)
    (h.labels a).1.injOn,← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  apply setLIntegral_mono' mx
  intro x hx
  rw [abs_of_pos (crossing_positive ..),← mul_assoc]
  have lo : (1 : ℝ≥0∞) ≤ 2 * ENNReal.ofReal (crossingRate G F a x) := by
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [crossingRate,← mul_div_assoc,le_div_iff₀ (F.jacobian_pos ..)]
    linarith only [stable x hx,sq_nonneg (w (G.position x a,x))]
  exact (one_mul _).symm.trans_le (mul_le_mul_left lo _)

/-- All coordinates are physical here. The residual allowance counts
entering labels, while the correction is averaged over tested windows. -/
theorem anchor_fees (h : TransversePair F G) {M : ℝ} (slow : ∀ z, |w z| ≤ M)
    {I : Finset ℕ} {a b : ℕ → ℝ} (ord : SeparatedSteps I a b)
    {A X : ℕ → Set ℝ} (mx : ∀ i ∈ I, MeasurableSet (X i))
    (stable : ∀ i ∈ I, ∀ x ∈ X i,
      F.jacobian (G.position x (a i)) (crossingLabel G F (a i) x) ≤ 2)
    (d l : ℝ) {E : ℕ → ℝ → ℝ≥0∞} {Q : ℕ → ℝ → ℝ} {J V : ℝ≥0∞}
    (paths : (∑ i ∈ I, ∫⁻ y, E i y) ≤ J)
    (turns : (∑ i ∈ I, ∫⁻ x in A i, meanTurn (Q i) (offsetPairs l) x) ≤ V) :
    (∑ i ∈ I, anchorFee F G (a i) (b i) d l (A i) (X i) (Q i)
      (E i ∘ crossingLabel G F (a i))) ≤
      (ENNReal.ofReal d + 8) *
        (ENNReal.ofReal (2 * M ^ 2) * (∑ i ∈ I, volume (X i)) + ∫⁻ t, lineFlux v t) +
      (4 * J + ENNReal.ofReal (2 * π) * V) := by
  have path : (∑ i ∈ I, ∫⁻ x in X i, E i (crossingLabel G F (a i) x)) ≤ 2 * J := by
    apply le_trans _ (mul_le_mul_right paths _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => entering_residual h _ (mx i hi) (stable i hi) (E i)
  unfold anchorFee
  simp only [Function.comp_apply,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [show (4 : ℝ≥0∞) * J = 2 * (2 * J) by rw [← mul_assoc]; norm_num]
  exact add_le_add (mul_le_mul_right (distortion_budget h slow ord mx) _)
    (add_le_add (mul_le_mul_right path _) (mul_le_mul_right turns _))

end SquarePacking.WastedSpace.SharpWaste.Gap
