module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OffsetMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # How path error and the variation of accumulated turns affect clipped phase distances -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real Filter

variable {D H : ℝ → ℂ} {T Q : ℝ → ℝ} {E : ℝ → ℝ≥0∞}

private theorem pair_difference {u v a b : ℂ} (unit : ‖b‖ = 1) (z w : ℝ) :
    |‖u - v‖ - ‖a - b‖| ≤ ‖u - a * gridPhase z‖ + ‖v - b * gridPhase w‖ +
      2 * π * |z - w| := by
  have eq : ‖a * gridPhase z - b * gridPhase z‖ = ‖a - b‖ := by
    rw [← sub_mul,norm_mul,norm_gridPhase,mul_one]
  rw [← eq]
  apply (abs_norm_sub_norm_le ..).trans
  rw [show u - v - (a * gridPhase z - b * gridPhase z) =
    ((u - a * gridPhase z) - (v - b * gridPhase w)) + b * (gridPhase z - gridPhase w) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul b,unit,one_mul]
  exact add_le_add (norm_sub_le ..) (norm_gridPhase_sub_le ..)

theorem clipped_change (μ : Measure Point) [IsProbabilityMeasure μ] (x d : ℝ)
    (md : Measurable D) (ud : ∀ t, ‖D t‖ = 1) (mh : Measurable H) (uh : ∀ t, ‖H t‖ = 1)
    (me : Measurable E)
    (cost : ∀ᵐ z ∂μ, ‖D (x + z.1) - H (x + z.1) * gridPhase (Q (x + z.1))‖ₑ ≤ E (x + z.1) ∧
      ‖D (x + z.2) - H (x + z.2) * gridPhase (Q (x + z.2))‖ₑ ≤ E (x + z.2)) :
    ENNReal.ofReal |clippedMean D μ d x - clippedMean H μ d x| ≤
      (∫⁻ z, E (x + z.1) ∂μ) + (∫⁻ z, E (x + z.2) ∂μ) +
        ENNReal.ofReal (2 * π) * meanTurn Q μ x := by
  have cut (a b : ℝ) : |min d a - min d b| ≤ |a - b| := by
    simpa using abs_min_sub_min_le_max d a d b
  have mf : Measurable (fun z : Point => E (x + z.1)) :=
    me.comp (measurable_const.add measurable_fst)
  have ms : Measurable (fun z : Point => E (x + z.2)) :=
    me.comp (measurable_const.add measurable_snd)
  have mb : Measurable (fun z : Point => E (x + z.1) + E (x + z.2)) := mf.add ms
  apply (ENNReal.ofReal_le_ofReal (cut _ _)).trans
  unfold pairMean meanTurn
  rw [← integral_sub (unit_pair_integrable md ud μ x) (unit_pair_integrable mh uh μ x),
    ← Real.norm_eq_abs,ofReal_norm,← lintegral_add_left mf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left mb]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply lintegral_mono_ae
  filter_upwards [cost] with z step
  rw [← ofReal_norm,Real.norm_eq_abs]
  apply (ENNReal.ofReal_le_ofReal (pair_difference (uh _) (Q (x + z.1)) (Q (x + z.2)))).trans
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ENNReal.ofReal_mul (by positivity),ofReal_norm,ofReal_norm]
  exact add_le_add (add_le_add step.1 step.2) le_rfl

theorem shifted_errors {l : ℝ} (pl : 0 < l) (me : Measurable E)
    {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X) :
    let μ := offsetPairs l
    (∫⁻ x in A, (∫⁻ z, E (x + z.1) ∂μ) + (∫⁻ z, E (x + z.2) ∂μ)) ≤
      2 * ∫⁻ y in X, E y := by
  intro μ
  let := offsets_probability pl
  have avg : Measurable (fun x => ∫⁻ t, E (x + t) ∂offsets l) := by
    have m : Measurable (Function.uncurry fun x t => E (x + t)) :=
      me.comp (measurable_fst.add measurable_snd)
    exact m.lintegral_prod_right
  have first (x : ℝ) : (∫⁻ z, E (x + z.1) ∂μ) = ∫⁻ t, E (x + t) ∂offsets l := by
    have m : Measurable (fun z : Point => E (x + z.1)) :=
      me.comp (measurable_const.add measurable_fst)
    unfold μ offsetPairs
    rw [lintegral_prod _ m.aemeasurable]
    simp
  have second (x : ℝ) : (∫⁻ z, E (x + z.2) ∂μ) = ∫⁻ t, E (x + t) ∂offsets l := by
    have m : Measurable (fun z : Point => E (x + z.2)) :=
      me.comp (measurable_const.add measurable_snd)
    unfold μ offsetPairs
    rw [lintegral_prod_symm _ m.aemeasurable]
    simp
  simp_rw [first,second]
  rw [lintegral_add_left avg,← two_mul]
  exact mul_le_mul_right (shifted_density _ me ma mx (fun x hx => offset_mem.mono (padded x hx))) _

/-- Each physical path is charged twice, no matter how many windows
contain it. The start and end fields can also be constant on an interval. -/
theorem clipped_residual {l : ℝ} (pl : 0 < l) (d : ℝ)
    (md : Measurable D) (ud : ∀ t, ‖D t‖ = 1) (mh : Measurable H) (uh : ∀ t, ‖H t‖ = 1)
    (me : Measurable E) {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X)
    (cost : ∀ t ∈ X, ‖D t - H t * gridPhase (Q t)‖ₑ ≤ E t) :
    let μ := offsetPairs l
    (∫⁻ x in A, ENNReal.ofReal |clippedMean D μ d x - clippedMean H μ d x|) ≤
      2 * (∫⁻ t in X, E t) + ENNReal.ofReal (2 * π) * ∫⁻ x in A, meanTurn Q μ x := by
  intro μ
  let inst : IsProbabilityMeasure μ := pair_probability pl
  have first : Measurable (Function.uncurry fun x => fun z : Point => E (x + z.1)) :=
    me.comp (measurable_fst.add measurable_snd.fst)
  have second : Measurable (Function.uncurry fun x => fun z : Point => E (x + z.2)) :=
    me.comp (measurable_fst.add measurable_snd.snd)
  have both : Measurable (fun x => (∫⁻ z, E (x + z.1) ∂μ) + (∫⁻ z, E (x + z.2) ∂μ)) :=
    first.lintegral_prod_right.add second.lintegral_prod_right
  apply le_trans _ (add_le_add (shifted_errors pl me ma mx padded) le_rfl)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left both]
  apply setLIntegral_mono' ma
  intro x hx
  exact clipped_change μ x d md ud mh uh me ((offset_support pl).mono fun z hz =>
    ⟨cost _ (padded x hx _ hz.1),cost _ (padded x hx _ hz.2)⟩)

end SquarePacking.WastedSpace.SharpWaste.Gap
