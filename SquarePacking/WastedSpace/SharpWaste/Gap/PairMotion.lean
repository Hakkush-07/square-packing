module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AverageMap
import Mathlib.Tactic.Linarith

/-! # Transporting two independent uniform offsets -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter

variable {l : ℝ} {T j : ℝ → ℝ} {D : ℝ → ℂ}

def pairMean (D : ℝ → ℂ) (μ : Measure Point) (x : ℝ) :=
  ∫ z, ‖D (x + z.1) - D (x + z.2)‖ ∂μ

theorem pairMean_measurable (md : Measurable D) (μ : Measure Point) [SFinite μ] :
    Measurable (pairMean D μ) := by
  have m : Measurable (Function.uncurry fun x : ℝ => fun z : Point =>
      ‖D (x + z.1) - D (x + z.2)‖) :=
    ((md.comp (measurable_fst.add measurable_snd.fst)).sub
      (md.comp (measurable_fst.add measurable_snd.snd))).norm
  exact (m.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem pairMean_nonneg (D : ℝ → ℂ) (μ : Measure Point) (x : ℝ) : 0 ≤ pairMean D μ x :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem unit_pair_integrable (md : Measurable D) (unit : ∀ t, ‖D t‖ = 1)
    (μ : Measure Point) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (fun z : Point => ‖D (x + z.1) - D (x + z.2)‖) μ := by
  have m : Measurable (fun z : Point => D (x + z.1) - D (x + z.2)) :=
    (md.comp (measurable_const.add measurable_fst)).sub
      (md.comp (measurable_const.add measurable_snd))
  apply (integrable_const (μ := μ) (2 : ℝ)).mono' m.norm.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans_eq (by rw [unit,unit]; norm_num)

private theorem pair_slice (md : Measurable D) (unit : ∀ t, ‖D t‖ = 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    let f := fun t => ∫ z, ‖D t - D (x + z)‖ ∂ν
    Measurable f ∧ ∀ t, |f t| ≤ 2 := by
  intro f
  have m : Measurable (Function.uncurry fun t z => ‖D t - D (x + z)‖) :=
    ((md.comp measurable_fst).sub (md.comp (measurable_const.add measurable_snd))).norm
  refine ⟨(m.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable,?_⟩
  intro t
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (μ := ν) (C := 2) ?_).trans_eq (by simp)
  · exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le ..).trans_eq (by rw [unit,unit]; norm_num)

theorem pair_motion (pl : 0 < l) (dT : ∀ t, HasDerivAt T (j t) t)
    (cj : Continuous j) (pj : ∀ t, 0 < j t)
    (md : Measurable D) (unit : ∀ t, ‖D t‖ = 1) (x : ℝ) :
    |pairMean D (offsetPairs l) (T x) - pairMean (D ∘ T) (offsetPairs l) x| ≤
      8 * (∫ u, |j (x + u) - 1| ∂offsets l) := by
  let := offsets_probability pl
  let ν := offsets l
  have ct : Continuous T := continuous_iff_continuousAt.mpr fun t => (dT t).continuousAt
  let f := fun t => ∫ z, ‖D t - D (T x + z)‖ ∂ν
  let g := fun t => ∫ z, ‖D t - D (T (x + z))‖ ∂ν
  obtain ⟨mf,bf⟩ := pair_slice md unit ν (T x)
  let W := ∫ u, |j (x + u) - 1| ∂ν
  have step : |(∫ u, f (T x + u) ∂ν) - (∫ u, f (T (x + u)) ∂ν)| ≤ 4 * W :=
    move_average pl dT cj pj mf bf x
  have inside (t : ℝ) : |f t - g t| ≤ 4 * W := by
    apply move_average pl dT cj pj (f := fun y => ‖D t - D y‖)
      (measurable_const.sub md).norm _ x
    intro y
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans_eq (by rw [unit,unit]; norm_num)
  have im : Integrable (fun u => f (T (x + u))) ν :=
    (integrable_const (2 : ℝ)).mono'
      (mf.comp (ct.measurable.comp (measurable_const.add measurable_id'))).aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (bf _))
  have last := unit_pair_integrable (md.comp ct.measurable) (fun t => unit (T t)) (ν.prod ν) x
  have tail : |(∫ u, f (T (x + u)) ∂ν) - (∫ u, g (T (x + u)) ∂ν)| ≤ 4 * W := by
    have ig : Integrable (fun u => g (T (x + u))) ν := last.integral_prod_left
    rw [← integral_sub im ig,← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le_const (μ := ν) (C := 4 * W) ?_).trans_eq (by simp)
    exact ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (inside _)
  unfold pairMean offsetPairs
  rw [integral_prod _ (unit_pair_integrable md unit (ν.prod ν) (T x)),integral_prod _ last]
  change |(∫ u, f (T x + u) ∂ν) - (∫ u, g (T (x + u)) ∂ν)| ≤ 8 * W
  exact (abs_sub_le _ _ _).trans ((add_le_add step tail).trans_eq (by ring))

end SquarePacking.WastedSpace.SharpWaste.Gap
