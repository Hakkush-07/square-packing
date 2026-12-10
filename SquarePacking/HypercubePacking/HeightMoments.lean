module

public import SquarePacking.HypercubePacking.Height
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The variance of the height of a uniform point of a unit hypercube -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory

namespace SquarePacking.HypercubePacking

private def unitIntervalLaw : Measure ℝ := volume.restrict (Icc (-(1/2)) (1/2))

private instance : IsProbabilityMeasure unitIntervalLaw where
  measure_univ := by norm_num [unitIntervalLaw, Real.volume_Icc]

private theorem interval_variance : variance id unitIntervalLaw = 1 / 12 := by
  have hmean : ∫ x : ℝ, x ∂unitIntervalLaw = 0 := by
    rw [unitIntervalLaw, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num),
      integral_id]
    norm_num
  rw [variance_eq_integral aemeasurable_id]
  simp only [id_eq,hmean,sub_zero]
  rw [unitIntervalLaw, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num),
    integral_pow]
  norm_num

/-- The variance of a linear form in the centered coordinates is the sum of
the squared coefficients divided by twelve. -/
theorem variance_intrinsic_linear {d : ℕ} (a : Point d) :
    variance (fun u : Point d => ∑ j, a j * u j)
      (volume.restrict (Icc (fun _ : Fin d => -(1/2 : ℝ)) (fun _ => 1/2))) =
    (∑ j, a j ^ 2) / 12 := by
  have hbase : MemLp id 2 unitIntervalLaw :=
    memLp_of_bounded (ae_restrict_mem (μ := volume) measurableSet_Icc)
      measurable_id.aestronglyMeasurable 2
  have h := variance_sum_pi (μ := fun _ : Fin d => unitIntervalLaw)
    (X := fun j (x : ℝ) => a j * x) fun j => hbase.const_mul (a j)
  have hvar (j : Fin d) :
      variance (fun x : ℝ => a j * x) unitIntervalLaw = a j ^ 2 * (1 / 12) := by
    rw [show (fun x : ℝ => a j * x) = (fun x : ℝ => a j * id x) from rfl,
      variance_const_mul, interval_variance]
  rw [← pi_univ_Icc,show (volume : Measure (Point d)) = Measure.pi (fun _ => volume) from rfl,
    Measure.restrict_pi_pi]
  rw [show (∑ j : Fin d, fun u : Point d => a j * u j) = (fun u => ∑ j, a j * u j) by
    funext u; simp] at h
  simp_rw [hvar] at h
  simpa only [← Finset.sum_mul, unitIntervalLaw, div_eq_mul_inv, one_mul] using h

/-- Uniform volume in a unit hypercube has variance `1/12` in each physical
coordinate, independently of orientation. -/
theorem UnitCube.height_variance {d : ℕ} (q : UnitCube d) (i : Fin d) :
    variance (fun p : Point d => p i - q.center i) (volume.restrict q.closedTile) = 1/12 := by
  let H := Icc (fun _ : Fin d => -(1/2 : ℝ)) (fun _ => 1/2)
  have hm : MeasurePreserving q.coord (volume.restrict q.closedTile) (volume.restrict H) :=
    q.measurePreserving_coord.restrict_preimage measurableSet_Icc
  let f (u : Point d) := ∑ j, q.heightRow i j * u j
  have he : (fun p : Point d => p i - q.center i) = fun p => f (q.coord p) := by
    funext p
    have h := q.height_displacement i (q.coord p)
    rwa [UnitCube.coord,q.frame.symm_apply_apply] at h
  have hf : Measurable f := Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.mul (measurable_pi_apply j)
  rw [he,hm.variance_fun_comp hf.aemeasurable,variance_intrinsic_linear,
    q.sum_sq_heightRow]

end SquarePacking.HypercubePacking
