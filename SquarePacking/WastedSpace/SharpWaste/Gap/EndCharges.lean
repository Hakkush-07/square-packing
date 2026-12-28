module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CarryDistortion
import Mathlib.Tactic.Ring

/-! # Changing variables on the final leaf of a moving average -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

def sectionExcess (G : TransverseFlow w r) (g : Point → ℝ) (B a x : ℝ) :=
  ENNReal.ofReal (|endRate G g a x| - B)

theorem section_excess_measurable (hw : ContDiff ℝ 1 w) (hg : ContDiff ℝ 1 g)
    (B a : ℝ) : Measurable (sectionExcess G g B a) := by
  have c : Continuous (onLeaf G a) := continuous_id'.prodMk (G.continuous_trajectory a)
  have m : Continuous (endRate G g a) :=
    (hw.continuous.comp (continuous_swap.comp c)).mul (hg.continuous.comp c)
  exact (m.abs.sub continuous_const).measurable.ennreal_ofReal

/-- Both end costs use the ordinary physical abscissa on their own leaf. -/
theorem end_change (h : TransversePair F G) (hg : ContDiff ℝ 1 g) (B a b : ℝ)
    {X : Set ℝ} (mx : MeasurableSet X) :
    (∫⁻ x in X, endExcess F G g a b B x) =
      (∫⁻ x in X, sectionExcess G g B a x) +
      (∫⁻ x in carryX F G a b '' X, sectionExcess G g B b x) +
      ENNReal.ofReal B * ∫⁻ x in X, carryDistortion F G a b x := by
  have mono : StrictMono (carryX F G a b) :=
    (h.ordered_x b).comp (crossing_increasing G F h.smooth h.normal a)
  have u : Continuous (carryRate F G a b) :=
    ((h.speed_continuous b).comp (h.crossing_continuous a)).mul (h.rate_continuous a)
  have m : Measurable (fun x =>
      ENNReal.ofReal B * carryDistortion F G a b x) :=
    measurable_const.mul (u.sub continuous_const).abs.measurable.ennreal_ofReal
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := carryRate F G a b) mx
    (fun x _ => (h.carry_derivative a b x).hasDerivWithinAt) mono.injective.injOn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (section_excess_measurable h.other hg B a),← lintegral_add_right _ m]
  apply lintegral_congr
  intro x
  rw [abs_of_pos (carry_positive ..),mul_comm (ENNReal.ofReal (carryRate F G a b x))]
  rfl

def endpointCost (F : TransverseFlow v s) (G : TransverseFlow w r) (g : Point → ℝ)
    (B a b : ℝ) (X : Set ℝ) :=
  (∫⁻ x in X, sectionExcess G g B a x) +
    ∫⁻ x in carryX F G a b '' X, sectionExcess G g B b x

theorem end_budget (h : TransversePair F G) (hg : ContDiff ℝ 1 g)
    {M : ℝ} (slow : ∀ z, |w z| ≤ M) (B : ℝ)
    {I : Finset ℕ} {a b : ℕ → ℝ} (ord : SeparatedSteps I a b)
    {X : ℕ → Set ℝ} (mx : ∀ i ∈ I, MeasurableSet (X i)) :
    (∑ i ∈ I, ∫⁻ x in X i, endExcess F G g (a i) (b i) B x) ≤
      (∑ i ∈ I, endpointCost F G g B (a i) (b i) (X i)) +
      ENNReal.ofReal B *
        (ENNReal.ofReal (2 * M ^ 2) * (∑ i ∈ I, volume (X i)) + ∫⁻ t, lineFlux v t) := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right (distortion_budget h slow ord mx) _))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun i hi => end_change h hg B (a i) (b i) (mx i hi)).le

theorem endpoint_zero {M C : ℝ} (slow : ∀ z, |w z| ≤ M) (small : ∀ z, |g z| ≤ C)
    (a b : ℝ) (X : Set ℝ) : endpointCost F G g (M * C) a b X = 0 := by
  have eq (u x : ℝ) : sectionExcess G g (M * C) u x = 0 := by
    apply ENNReal.ofReal_eq_zero.mpr
    apply sub_nonpos.mpr
    rw [endRate,abs_mul]
    exact mul_le_mul (slow _) (small _) (abs_nonneg _) ((abs_nonneg _).trans (slow 0))
  simp only [endpointCost,eq,lintegral_zero,zero_add]

end SquarePacking.WastedSpace.SharpWaste.Gap
