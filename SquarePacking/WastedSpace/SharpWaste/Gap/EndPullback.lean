module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafTrace
import Mathlib.Tactic.Linarith

/-! # Comparing a predicted phase in the original windows to a final trace -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real Spans

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

private theorem density_lower {u j m h : ℝ} (pj : 0 < j) (nu : 0 ≤ u) (hu : u ≤ 2) :
    ENNReal.ofReal h ≤ ENNReal.ofReal |j| * ENNReal.ofReal u +
      2 * ENNReal.ofReal |j - 1| + ENNReal.ofReal |u - m| + ENNReal.ofReal |m - h| := by
  rw [abs_of_pos pj,← ENNReal.ofReal_mul pj.le,
    ← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
  have prod := (mul_le_mul_of_nonneg_left (neg_le_abs (j - 1)) nu).trans
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  have bound : h ≤ j * u + 2 * |j - 1| + |u - m| + |m - h| := by
    linarith only [prod,neg_le_abs (u - m),neg_le_abs (m - h)]
  apply (ENNReal.ofReal_le_ofReal bound).trans
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Keep the original offsets when comparing to the predicted field H.
The density costs two units of distortion and the offsets cost eight.
Each pointwise phase error is integrated only twice. A separate
smooth correction Q enters only through its variation. -/
theorem end_pullback (pair : TransversePair F G) (a b : ℝ) {l : ℝ} (pl : 0 < l)
    {D H : ℝ → ℂ} (md : Measurable D) (ud : ∀ t, ‖D t‖ = 1)
    (mh : Measurable H) (uh : ∀ t, ‖H t‖ = 1)
    {Q : ℝ → ℝ} (mq : Measurable Q)
    {A X Y : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X)
    (finish : carryX F G a b '' A ⊆ Y) :
    (∫⁻ x in A, ENNReal.ofReal (pairMean H (offsetPairs l) x)) ≤
      (∫⁻ x in Y, ENNReal.ofReal (pairMean D (offsetPairs l) x)) +
      10 * (∫⁻ x in X, carryDistortion F G a b x) +
      (2 * (∫⁻ x in X, ‖D (carryX F G a b x) - H x * gridPhase (Q x)‖ₑ) +
        ENNReal.ofReal (2 * π) * ∫⁻ x in A, meanTurn Q (offsetPairs l) x) := by
  let T := carryX F G a b
  let μ := offsetPairs l
  let prob : IsProbabilityMeasure μ := pair_probability pl
  have cj : Continuous (carryRate F G a b) :=
    ((pair.speed_continuous _).comp (pair.crossing_continuous _)).mul (pair.rate_continuous _)
  have ct : Continuous T := (pair.x_continuous _).comp (pair.crossing_continuous _)
  have mono : StrictMono T :=
    (pair.ordered_x b).comp (crossing_increasing G F pair.smooth pair.normal a)
  have mt := md.comp ct.measurable
  have unit (x) : ‖(D ∘ carryX F G a b) x‖ = 1 := ud _
  have sub : A ⊆ X := fun x hx => by
    simpa using padded x hx 0 (left_mem_Icc.mpr pl.le)
  have loss := clipped_residual (Q := Q) pl 2 mt unit mh uh
    (mt.sub (mh.mul (continuous_gridPhase.measurable.comp mq))).eNorm ma mx padded
    (fun _ _ => le_rfl)
  simp only [T,clippedMean,min_eq_right (pairMean_two unit (offsetPairs l) _),
    min_eq_right (pairMean_two uh (offsetPairs l) _)] at loss
  have move := offset_error pl md ud (pair.carry_derivative a b) cj (carry_positive F G a b)
    2 ma mx padded
  simp only [offsetError,clippedMean,min_eq_right (pairMean_two ud (offsetPairs l) _),
    min_eq_right (pairMean_two unit (offsetPairs l) _)] at move
  have left := (pairMean_measurable md μ).comp ct.measurable
  let J := fun z => ENNReal.ofReal |carryRate F G a b z| *
    ENNReal.ofReal (pairMean D (offsetPairs l) (carryX F G a b z))
  have mul : Measurable J := cj.abs.measurable.ennreal_ofReal.mul left.ennreal_ofReal
  have rate : Measurable (fun z => 2 * carryDistortion F G a b z) :=
    measurable_const.mul (cj.sub continuous_const).abs.measurable.ennreal_ofReal
  have both : Measurable (fun z => J z + 2 * carryDistortion F G a b z) := mul.add rate
  have all : Measurable (fun z => J z + 2 * carryDistortion F G a b z +
      ENNReal.ofReal |pairMean D μ (T z) - pairMean (D ∘ T) μ z|) :=
    both.add (continuous_abs.measurable.comp (left.sub (pairMean_measurable mt μ))).ennreal_ofReal
  dsimp only [J,T,μ] at mul both all
  rw [show (10 : ℝ≥0∞) = 2 + 8 by norm_num,add_mul,← add_assoc _ _ (8 * _)]
  apply le_trans _ (add_le_add (add_le_add (add_le_add (lintegral_mono_set finish)
    (mul_le_mul_right (lintegral_mono_set sub) _)) move) loss)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := carryRate F G a b) ma
    (fun x _ => (pair.carry_derivative a b x).hasDerivWithinAt) mono.injective.injOn,
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
    ← lintegral_add_left mul,← lintegral_add_left both,← lintegral_add_left all]
  exact lintegral_mono fun x => density_lower (m := pairMean (D ∘ T) μ x)
    (carry_positive ..) (pairMean_nonneg ..) (pairMean_two ud μ (T x))

end SquarePacking.WastedSpace.SharpWaste.Gap
