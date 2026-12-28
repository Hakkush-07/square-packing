module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PairResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The clipped phase integral on a transported family of anchors -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

open Real

def clippedValue (D : ℝ → ℂ) (d l : ℝ) (A : Set ℝ) :=
  ∫⁻ x in A, ENNReal.ofReal (clippedMean D (offsetPairs l) d x)

private theorem density_error {d j u v m : ℝ} (pj : 0 < j) (nd : 0 ≤ d) (hu : u ∈ Icc 0 d) :
    ENNReal.ofReal |j| * ENNReal.ofReal u ≤ ENNReal.ofReal v +
      ENNReal.ofReal d * ENNReal.ofReal |j - 1| + ENNReal.ofReal |u - m| +
      ENNReal.ofReal |m - v| := by
  rw [abs_of_pos pj,← ENNReal.ofReal_mul pj.le,← ENNReal.ofReal_mul nd]
  have h : j * u ≤ v + d * |j - 1| + |u - m| + |m - v| := by
    have prod := (mul_le_mul_of_nonneg_left (le_abs_self (j - 1)) hu.1).trans
      (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _))
    linarith only [prod,le_abs_self (u - m),le_abs_self (m - v)]
  apply (ENNReal.ofReal_le_ofReal h).trans
  apply ENNReal.ofReal_add_le.trans
  apply add_le_add _ le_rfl
  exact ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)

/-- One-sided transport on surviving anchors. The domain at the
right end is the actual physical image. The choice of accumulated
turns Q is independent of the cost of changing coordinates. -/
theorem anchor_transport (h : TransversePair F G) (a b : ℝ) {d l : ℝ}
    (nd : 0 ≤ d) (pl : 0 < l) {D H : ℝ → ℂ}
    (md : Measurable D) (ud : ∀ t, ‖D t‖ = 1) (mh : Measurable H) (uh : ∀ t, ‖H t‖ = 1)
    {E : ℝ → ℝ≥0∞} (me : Measurable E)
    {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X) (sub : A ⊆ X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X) {Q : ℝ → ℝ}
    (cost : ∀ t ∈ X, ‖D (carryX F G a b t) - H t * gridPhase (Q t)‖ₑ ≤ E t) :
    clippedValue D d l (carryX F G a b '' A) ≤ clippedValue H d l A +
      (ENNReal.ofReal d + 8) * (∫⁻ x in X, carryDistortion F G a b x) +
      (2 * (∫⁻ t in X, E t) +
        ENNReal.ofReal (2 * π) * ∫⁻ x in A, meanTurn Q (offsetPairs l) x) := by
  let T := carryX F G a b
  let μ := offsetPairs l
  let prob : IsProbabilityMeasure μ := pair_probability pl
  have cj : Continuous (carryRate F G a b) :=
    ((h.speed_continuous _).comp (h.crossing_continuous _)).mul (h.rate_continuous _)
  have ct : Continuous T := (h.x_continuous _).comp (h.crossing_continuous _)
  have mono : StrictMono T := (h.ordered_x b).comp (crossing_increasing G F h.smooth h.normal a)
  have mt := md.comp ct.measurable
  have start := (clippedMean_measurable mh μ d).ennreal_ofReal
  have move := (clippedMean_measurable md μ d).comp ct.measurable
  have mv := clippedMean_measurable mt μ d
  have mo : Measurable (offsetError D T d l) := by
    convert (move.sub mv).norm.ennreal_ofReal using 1
    funext x
    simp only [offsetError,Real.norm_eq_abs,Pi.sub_apply,Function.comp_apply,μ]
  have mc : Measurable (fun x => ENNReal.ofReal d * carryDistortion F G a b x) :=
    measurable_const.mul (cj.sub continuous_const).abs.measurable.ennreal_ofReal
  have pre : Measurable (fun x => ENNReal.ofReal (clippedMean H μ d x) +
      ENNReal.ofReal d * carryDistortion F G a b x) := start.add mc
  have all : Measurable (fun x => ENNReal.ofReal (clippedMean H μ d x) +
      ENNReal.ofReal d * carryDistortion F G a b x + offsetError D T d l x) := pre.add mo
  rw [add_mul,← add_assoc (clippedValue H d l A) (ENNReal.ofReal d * _) _]
  apply le_trans _ (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_right (lintegral_mono_set sub) _))
    (offset_error pl md ud (h.carry_derivative a b) cj (carry_positive F G a b) d ma mx padded))
    (clipped_residual pl d mt (fun t => ud (T t)) mh uh me ma mx padded (Q := Q) cost))
  rw [clippedValue,lintegral_image_eq_lintegral_abs_deriv_mul (f' := carryRate F G a b) ma
    (fun x _ => (h.carry_derivative a b x).hasDerivWithinAt) mono.injective.injOn,
    clippedValue,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left start,
    ← lintegral_add_left pre,← lintegral_add_left all]
  exact lintegral_mono fun x => density_error (m := clippedMean (D ∘ T) μ d x)
    (carry_positive ..) nd (clippedMean_bounds D μ nd (T x))

end SquarePacking.WastedSpace.SharpWaste.Gap
