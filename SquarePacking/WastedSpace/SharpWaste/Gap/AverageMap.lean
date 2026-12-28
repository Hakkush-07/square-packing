module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OffsetLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving an interval average under an increasing change of abscissa -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter

variable {l : ℝ} {T j f : ℝ → ℝ}

theorem bounded_interval (mf : Measurable f) (bound : ∀ x, |f x| ≤ 2) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := (2 : ℝ)) measure_Ioc_lt_top.ne).mono'
    mf.aestronglyMeasurable (ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le (bound t))

/-- One copy of the distortion pays for density, and one for
the discrepancy at the right end of the averaging interval. -/
theorem move_average (pl : 0 < l) (dT : ∀ t, HasDerivAt T (j t) t)
    (cj : Continuous j) (pj : ∀ t, 0 < j t)
    (mf : Measurable f) (bound : ∀ t, |f t| ≤ 2) (x : ℝ) :
    |(∫ u, f (T x + u) ∂offsets l) - (∫ u, f (T (x + u)) ∂offsets l)| ≤
      4 * (∫ u, |j (x + u) - 1| ∂offsets l) := by
  let b := x + l
  have le : x ≤ b := le_add_of_nonneg_right pl.le
  have ct : Continuous T := continuous_iff_continuousAt.mpr fun t => (dT t).continuousAt
  have sub : (∫ t in x..b, f (T t) * j t) = ∫ u in T x..T b, f u :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg ct.continuousOn
      (fun t _ => dT t) (fun t _ => (pj t).le)
  have ig : IntervalIntegrable (fun t => f (T t)) volume x b :=
    bounded_interval (mf.comp ct.measurable) (fun t => bound (T t)) x b
  have ij := cj.intervalIntegrable (μ := volume) x b
  let D := ∫ t in x..b, |j t - 1|
  have width : |T b - (T x + l)| ≤ D := by
    have eq : (∫ t in x..b, j t - 1) = T b - (T x + l) := by
      rw [intervalIntegral.integral_sub ij intervalIntegrable_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dT t) ij,
        intervalIntegral.integral_const,smul_eq_mul]
      unfold b
      ring
    rw [← eq]
    exact intervalIntegral.abs_integral_le_integral_abs le
  have tail : |∫ t in T b..T x + l, f t| ≤ 2 * D := by
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ =>
      (Real.norm_eq_abs _).trans_le (bound t))).trans
    rw [abs_sub_comm]
    exact mul_le_mul_of_nonneg_left width zero_le_two
  have weight : |(∫ t in T x..T b, f t) - (∫ t in x..b, f (T t))| ≤ 2 * D := by
    have iw := ig.mul_continuousOn cj.continuousOn
    rw [← sub,← intervalIntegral.integral_sub iw ig]
    apply (intervalIntegral.abs_integral_le_integral_abs le).trans
    unfold D
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on le (iw.sub ig).abs
      ((continuous_const.mul (cj.sub continuous_const).abs).intervalIntegrable ..)
    intro t _
    rw [← mul_sub_one,abs_mul]
    exact mul_le_mul_of_nonneg_right (bound (T t)) (abs_nonneg _)
  have chain := intervalIntegral.integral_add_adjacent_intervals
    (bounded_interval mf bound (T x) (T b)) (bounded_interval mf bound (T b) (T x + l))
  rw [average_offsets pl (T x) f,average_offsets pl x (fun t => f (T t)),
    average_offsets pl x (fun t => |j t - 1|),← sub_div,abs_div,abs_of_pos pl,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ pl.le
  change |(∫ t in T x..T x + l, f t) - (∫ t in x..b, f (T t))| ≤ 4 * D
  rw [abs_le] at tail weight ⊢
  constructor <;> linarith only [chain,tail,weight]

end SquarePacking.WastedSpace.SharpWaste.Gap
