module

public import SquarePacking.WastedSpace.SharpWaste.Gap.InteriorArea
import Mathlib.Tactic.Linarith

/-! # A moving average restricted to the tested part of a leaf -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

/-- The constant part of the rate is charged only on the anchor set A.
The nonuniform part can be paid on the union X of the windows. -/
theorem restricted_variation {Q q : ℝ → ℝ}
    (dQ : ∀ x, HasDerivAt Q (q x) x) (cq : Continuous q) {l : ℝ}
    (μ : Measure Point) [IsProbabilityMeasure μ]
    (support : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) l ×ˢ Icc (0 : ℝ) l)
    {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X)
    {B : ℝ≥0∞} {f : ℝ → ℝ≥0∞} (mf : Measurable f)
    (pay : ∀ x ∈ X, ‖q x‖ₑ ≤ f x + B) :
    (∫⁻ x in A, ∫⁻ z, ENNReal.ofReal |Q (x + z.1) - Q (x + z.2)| ∂μ) ≤
      ENNReal.ofReal l * ((∫⁻ x in X, f x) + B * volume A) := by
  rw [mul_add,← lintegral_indicator mx,← moving_window l _ (mf.indicator mx),
    ← mul_assoc, mul_comm (ENNReal.ofReal l) B,← setLIntegral_const]
  apply le_trans _ (add_le_add (setLIntegral_le_lintegral A _) le_rfl)
  rw [← lintegral_add_right _ measurable_const]
  apply setLIntegral_mono' ma
  intro x hx
  have est : (∫⁻ t in Icc 0 l, ‖q (x + t)‖ₑ) ≤
      (∫⁻ t in Icc 0 l, X.indicator f (x + t)) + B * ENNReal.ofReal l := by
    rw [← show volume (Icc 0 l) = ENNReal.ofReal l by
      rw [Real.volume_Icc,sub_zero],← setLIntegral_const,
      ← lintegral_add_right _ measurable_const]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    rw [indicator_of_mem (padded x hx t ht)]
    exact pay _ (padded x hx t ht)
  apply le_trans _ est
  have h := lintegral_mono_ae (f := fun z : Point =>
    ENNReal.ofReal |Q (x + z.1) - Q (x + z.2)|)
    (g := fun _ => ∫⁻ t in Icc 0 l, ‖q (x + t)‖ₑ)
    (support.mono fun _ hz => pair_variation cq dQ x hz.1 hz.2)
  simpa only [lintegral_const,measure_univ,mul_one] using h

/-- The nonconstant parts of the two end rates. -/
def endExcess (F : TransverseFlow v s) (G : TransverseFlow w r)
    (g : Point → ℝ) (a b B x : ℝ) :=
  ENNReal.ofReal (|endRate G g a x| - B) +
  ENNReal.ofReal (|endRate G g b (carryX F G a b x)| - B) * ENNReal.ofReal (carryRate F G a b x) +
  ENNReal.ofReal B * ENNReal.ofReal |carryRate F G a b x - 1|

theorem end_excess_measurable (h : TransversePair F G) (hg : ContDiff ℝ 1 g) (a b B : ℝ) :
    Measurable (endExcess F G g a b B) := by
  have c (i : ℝ) : Continuous (onLeaf G i) :=
    continuous_id'.prodMk (G.continuous_trajectory i)
  have m (i : ℝ) : Continuous (endRate G g i) :=
    (h.other.continuous.comp (continuous_swap.comp (c i))).mul (hg.continuous.comp (c i))
  have t := (h.x_continuous b).comp (h.crossing_continuous a)
  have u : Continuous (carryRate F G a b) :=
    ((h.speed_continuous b).comp (h.crossing_continuous a)).mul (h.rate_continuous a)
  exact (((m a).abs.sub continuous_const).measurable.ennreal_ofReal.add
    ((((m b).comp t).abs.sub continuous_const).measurable.ennreal_ofReal.mul
      u.measurable.ennreal_ofReal)).add (measurable_const.mul
        ((u.sub continuous_const).abs.measurable.ennreal_ofReal))

private theorem endpoint_price (u v j x : ℝ) {B : ℝ} (p : 0 < j) (nb : 0 ≤ B) :
    ‖x + v * j - u‖ₑ ≤ ‖x‖ₑ + (ENNReal.ofReal (|u| - B) +
      ENNReal.ofReal (|v| - B) * ENNReal.ofReal j +
      ENNReal.ofReal B * ENNReal.ofReal |j - 1|) + ENNReal.ofReal (2 * B) := by
  rw [← ofReal_norm,← ofReal_norm,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_comm (ENNReal.ofReal (|v| - B)),← ENNReal.ofReal_mul p.le,← ENNReal.ofReal_mul nb]
  have est := (abs_sub (x + v * j) u).trans
    (add_le_add (abs_add_le x (v * j)) le_rfl)
  rw [abs_mul,abs_of_pos p] at est
  have h : |x + v * j - u| ≤ |x| + (|u| - B + j * (|v| - B) + B * |j - 1|) + 2 * B := by
    linarith only [est,mul_le_mul_of_nonneg_left (le_abs_self (j - 1)) nb]
  apply (ENNReal.ofReal_le_ofReal h).trans
  apply ENNReal.ofReal_add_le.trans
  apply add_le_add _ le_rfl
  apply ENNReal.ofReal_add_le.trans
  apply add_le_add le_rfl
  exact ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)

theorem turn_window (h : TransversePair F G) (hg : ContDiff ℝ 1 g)
    {l B : ℝ} (nb : 0 ≤ B) (μ : Measure Point) [IsProbabilityMeasure μ]
    (support : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) l ×ˢ Icc (0 : ℝ) l)
    {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X) (a b : ℝ) :
    let Q := physicalTurns F G g a b
    (∫⁻ x in A, ∫⁻ z, ENNReal.ofReal |Q (x + z.1) - Q (x + z.2)| ∂μ) ≤
      ENNReal.ofReal l * ((∫⁻ x in X, ‖physicalInner F G g a b x‖ₑ) +
        (∫⁻ x in X, endExcess F G g a b B x) + ENNReal.ofReal (2 * B) * volume A) := by
  intro Q
  have m := (physicalInner_continuous h hg a b).measurable.eNorm
  rw [← lintegral_add_left m]
  apply restricted_variation (h.physical_derivative hg a b) (h.physical_continuous hg a b)
    μ support ma mx padded (m.add (end_excess_measurable h hg a b B))
  exact fun x _ => endpoint_price _ _ _ _ (carry_positive F G a b x) nb

end SquarePacking.WastedSpace.SharpWaste.Gap
