module

public import SquarePacking.Transport.PredictedLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From moving paths to straight sections

At each time the transverse segment from a path to its exit coordinate lies
in a strip about that coordinate. Integrating over exit coordinates counts
each point for a length exactly twice the displacement bound.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Total transverse variation within distance `D` of the line through `x`. -/
def stripVariation (q : Point → ℝ) (D x : ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Point, {z : Point | |z.1 - x| ≤ D}.indicator
    (fun z => ENNReal.ofReal |transverseDerivative q z|) p

private theorem measurable_strip {q : Point → ℝ} (hq : ContDiff ℝ 1 q) (D : ℝ) :
    Measurable (fun a : ℝ × Point => {z : Point | |z.1 - a.1| ≤ D}.indicator
      (fun z => ENNReal.ofReal |transverseDerivative q z|) a.2) := by
  have m : Measurable (fun a : ℝ × Point => ENNReal.ofReal |transverseDerivative q a.2|) :=
    ((continuous_transverseDerivative hq).comp continuous_snd).abs.measurable.ennreal_ofReal
  have ms : MeasurableSet {a : ℝ × Point | |a.2.1 - a.1| ≤ D} :=
    measurableSet_le ((continuous_fst.comp continuous_snd).sub continuous_fst).abs.measurable
      measurable_const
  exact m.indicator ms

theorem measurable_stripVariation {q : Point → ℝ} (hq : ContDiff ℝ 1 q) (D : ℝ) :
    Measurable (stripVariation q D) :=
  (measurable_strip hq D).lintegral_prod_right'

theorem lintegral_stripVariation {q : Point → ℝ} (hq : ContDiff ℝ 1 q) (D : ℝ) :
    (∫⁻ x, stripVariation q D x) =
      ENNReal.ofReal (2 * D) * ∫⁻ p, ENNReal.ofReal |transverseDerivative q p| := by
  unfold stripVariation
  rw [lintegral_lintegral_swap (measurable_strip hq D).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro p
  have eq : (fun x => {z : Point | |z.1 - x| ≤ D}.indicator
      (fun z => ENNReal.ofReal |transverseDerivative q z|) p) =
      (Icc (p.1 - D) (p.1 + D)).indicator (fun _ => ENNReal.ofReal |transverseDerivative q p|) := by
    funext x
    have iff : |p.1 - x| ≤ D ↔ p.1 - D ≤ x ∧ x ≤ p.1 + D := by
      rw [abs_le]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    simp only [indicator, mem_ofPred, mem_Icc, iff]
  rw [eq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    show p.1 + D - (p.1 - D) = 2 * D by ring, mul_comm]

private theorem transverse_difference {q : Point → ℝ} (hq : ContDiff ℝ 1 q)
    {x z D : ℝ} (hz : |z - x| ≤ D) (t : ℝ) :
    ENNReal.ofReal |q (z, t) - q (x, t)| ≤
      ∫⁻ u, {p : Point | |p.1 - x| ≤ D}.indicator
        (fun p => ENNReal.ofReal |transverseDerivative q p|) (u, t) := by
  have deriv (u : ℝ) : HasDerivAt (fun v => q (v, t)) (transverseDerivative q (u, t)) u :=
    (hq.differentiable_one (u, t)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u t))
  have h := (continuous_transverseDerivative hq).comp (continuous_id'.prodMk
    (continuous_const (y := t)))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => deriv u)
    (h.intervalIntegrable x z), ← Real.norm_eq_abs,
    intervalIntegral.norm_integral_eq_norm_integral_uIoc, ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  refine le_trans ?_ (setLIntegral_le_lintegral (μ := volume) (uIoc x z) _)
  apply setLIntegral_mono' measurableSet_uIoc
  intro u hu
  have hd := (abs_nonneg _).trans hz
  have hi := uIcc_subset_Icc (a₂ := x - D) (b₂ := x + D)
    (show x ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    (show z ∈ Icc _ _ from ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩)
    (uIoc_subset_uIcc hu)
  have mem : (u, t) ∈ {p : Point | |p.1 - x| ≤ D} :=
    show |u - x| ≤ D from abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  rw [indicator_of_mem mem, Real.eNorm_eq_ofReal_abs]

/-- No Jacobian bound is needed. The path can be chosen separately for each exit point. -/
theorem path_difference {q : Point → ℝ} (hq : ContDiff ℝ 1 q)
    {x D : ℝ} {z : ℝ → ℝ} (hc : Continuous z) (hz : ∀ t, |z t - x| ≤ D) (a b : ℝ) :
    ENNReal.ofReal |(∫ t in a..b, q (z t, t)) - (∫ t in a..b, q (x, t))| ≤
      stripVariation q D x := by
  have h₁ : Continuous (fun t => q (z t, t)) := hq.continuous.comp (hc.prodMk continuous_id')
  have h₂ : Continuous (fun t : ℝ => q (x, t)) :=
    hq.continuous.comp (continuous_const.prodMk continuous_id')
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable a b) (h₂.intervalIntegrable a b),
    ← Real.norm_eq_abs, intervalIntegral.norm_integral_eq_norm_integral_uIoc, ofReal_norm]
  unfold stripVariation
  have m : Measurable ({z : Point | |z.1 - x| ≤ D}.indicator
      (fun z => ENNReal.ofReal |transverseDerivative q z|)) :=
    (measurable_strip hq D).comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ m.aemeasurable]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t => ?_))
  rw [Real.eNorm_eq_ofReal_abs]
  exact transverse_difference hq (hz t) t

end SquarePacking.WastedSpace.SharpWaste
