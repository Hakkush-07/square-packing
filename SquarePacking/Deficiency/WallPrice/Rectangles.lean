module

public import SquarePacking.Deficiency.WallPeaks.High
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rectangle costs before taking a packing limit

Both the clipped variation and the two area integrals are
additive over consecutive time spans. Only the height interval
may be enlarged for the signed cancellation. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Spans Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ W μ : ℝ} {I : Finset ℤ}
    {q w : Point → ℝ≥0∞} {y x t : ℝ} {a b c : ℝ≥0∞}
    (Q : ↥I → Tube tile δ) (R : ↥I → Work)

/-- Density on physical heights. A long cell is charged at its
original label, the two area densities at their physical points. -/
def density (W μ : ℝ) (q w : Point → ℝ≥0∞) (a b c : ℝ≥0∞) (y t z : ℝ) :=
  a * cellValue W (fun i _ => peakVariation (Q i) (R i) μ y t) z +
    b * (∫⁻ u in Icc y t, q (u,z)) + c * ∫⁻ u in Icc y t, w (u,z)

theorem density_measurable (mq : Measurable q) (mw : Measurable w) :
    Measurable (density Q R W μ q w a b c y t) :=
  ((measurable_const.mul (cell_measurable fun _ => measurable_const)).add
    (measurable_const.mul mq.lintegral_prod_left')).add
    (measurable_const.mul mw.lintegral_prod_left')

private theorem adjacent (yx : y ≤ x) (xt : x ≤ t) (f : ℝ → ℝ≥0∞) :
    (∫⁻ u in Icc y x, f u) + (∫⁻ u in Icc x t, f u) = ∫⁻ u in Icc y t, f u := by
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, setLIntegral_congr Ioc_ae_eq_Icc.symm,
    setLIntegral_congr Ioc_ae_eq_Icc.symm,← lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc yx xt]

theorem density_add (yx : y ≤ x) (xt : x ≤ t) (z : ℝ) :
    density Q R W μ q w a b c y x z + density Q R W μ q w a b c x t z =
      density Q R W μ q w a b c y t z := by
  have peak (i) : peakVariation (Q i) (R i) μ y x + peakVariation (Q i) (R i) μ x t =
      peakVariation (Q i) (R i) μ y t := by
    simpa only [univ_inter,peakVariation] using eVariationOn.Icc_add_Icc
      (fun u => cut μ ((Q i).clipped (R i) u)) yx xt (mem_univ _)
  have add : cellValue W (fun i _ => peakVariation (Q i) (R i) μ y x) z +
      cellValue W (fun i _ => peakVariation (Q i) (R i) μ x t) z =
      cellValue W (fun i _ => peakVariation (Q i) (R i) μ y t) z := by
    unfold cellValue
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases m : z ∈ labels W i <;> simp [m,peak]
  unfold density
  rw [← add,← adjacent yx xt (fun u => q (u,z)),← adjacent yx xt (fun u => w (u,z))]
  simp only [mul_add]
  ac_rfl

private theorem plane {B : Set ℝ} (mq : Measurable q) :
    (∫⁻ z in B, ∫⁻ u in Icc y t, q (u,z)) = ∫⁻ z in Icc y t ×ˢ B, q z := by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod_symm _ mq.aemeasurable]

theorem rectangle (mq : Measurable q) (mw : Measurable w) (B : Set ℝ) :
    (∫⁻ z in B, density Q R W μ q w a b c y t z) =
      a * WallPeaks.high Q R W μ y t B +
        b * (∫⁻ z in Icc y t ×ˢ B, q z) + c * ∫⁻ z in Icc y t ×ˢ B, w z := by
  have mv : Measurable (fun z => cellValue W
      (fun i _ => peakVariation (Q i) (R i) μ y t) z) := cell_measurable fun _ => measurable_const
  have mb : Measurable (fun z => ∫⁻ u in Icc y t, q (u,z)) := mq.lintegral_prod_left'
  have mc : Measurable (fun z => ∫⁻ u in Icc y t, w (u,z)) := mw.lintegral_prod_left'
  have ma : Measurable (fun z => a * cellValue W
      (fun i _ => peakVariation (Q i) (R i) μ y t) z) := measurable_const.mul mv
  have md : Measurable (fun z => b * ∫⁻ u in Icc y t, q (u,z)) := measurable_const.mul mb
  unfold density
  rw [lintegral_add_left (show Measurable (fun z => a * cellValue W
    (fun i _ => peakVariation (Q i) (R i) μ y t) z + b * ∫⁻ u in Icc y t, q (u,z)) from ma.add md),
    lintegral_add_left ma,lintegral_const_mul _ mv, lintegral_const_mul _ mb,
    lintegral_const_mul _ mc,plane mq,plane mw]
  rfl

end SquarePacking.Deficiency.WallPrice
