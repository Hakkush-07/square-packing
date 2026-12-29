module

public import SquarePacking.Deficiency.Ordered.Arc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A periodic test on one arc

Change the end of the lift before using the Lipschitz estimate. This
keeps the quadratic error in the tilt, even for large travel errors.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Deficiency.Ordered

/-- The two uniform bounds for a nonnegative periodic test are B and K. -/
structure Test (h : ℝ → ℝ) (B K : ℝ) : Prop where
  periodic : Function.Periodic h 1
  nonneg : ∀ x, 0 ≤ h x
  bounded : ∀ x, h x ≤ B
  slope : ∀ x y, |h x - h y| ≤ K * |x - y|

namespace Test

variable {h : ℝ → ℝ} {B K : ℝ} (ht : Test h B K)

include ht

theorem bound_nonneg : 0 ≤ B := (ht.nonneg 0).trans (ht.bounded 0)

theorem slope_nonneg : 0 ≤ K := by
  simpa using (abs_nonneg _).trans (ht.slope 1 0)

theorem continuous : Continuous h := by
  have lip : LipschitzWith K.toNNReal h := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ ht.slope_nonneg, Real.dist_eq, Real.dist_eq]
    exact ht.slope x y
  exact lip.continuous

omit ht in
private theorem affine (a b c d : ℝ) :
    (∫ x in a..b, c + d * x) = (b - a) * c + d * ((b ^ 2 - a ^ 2) / 2) := by
  rw [intervalIntegral.integral_add (g := fun x => d * x) intervalIntegrable_const
    ((continuous_const.mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]

private theorem linear_estimate (v A : ℝ) :
    |∫ x in v..v + A, h x| ≤ |A| * h v + K * A ^ 2 / 2 := by
  rcases le_total 0 A with ha | ha
  · have hv : v ≤ v + A := by linarith
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hv fun x _ => ht.nonneg x),
      abs_of_nonneg ha]
    calc
      _ ≤ ∫ x in v..v + A, (h v - K * v) + K * x := by
        apply intervalIntegral.integral_mono_on hv (ht.continuous.intervalIntegrable _ _)
          ((continuous_const.add (continuous_const.mul continuous_id')).intervalIntegrable _ _)
        intro x hx
        have e := (le_abs_self _).trans (ht.slope x v)
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at e
        simp only [Pi.add_apply, Pi.mul_apply]
        linarith only [e]
      _ = _ := by rw [affine]; ring
  · have hv : v + A ≤ v := by linarith
    rw [intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hv fun x _ => ht.nonneg x),
      abs_of_nonpos ha]
    calc
      _ ≤ ∫ x in v + A..v, (h v + K * v) + (-K) * x := by
        apply intervalIntegral.integral_mono_on hv (ht.continuous.intervalIntegrable _ _)
          ((continuous_const.add (continuous_const.mul continuous_id')).intervalIntegrable _ _)
        intro x hx
        have e := (le_abs_self _).trans (ht.slope x v)
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at e
        simp only [Pi.add_apply, Pi.mul_apply]
        linarith only [e]
      _ = _ := by rw [affine]; ring

private theorem travel_estimate (v A L : ℝ) :
    |∫ x in v..v + L, h x| ≤ |A| * h v + K * A ^ 2 / 2 + B * |L - A| := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ht.continuous.intervalIntegrable v (v + A)) (ht.continuous.intervalIntegrable _ _)]
  refine (abs_add_le _ _).trans (add_le_add (ht.linear_estimate v A) ?_)
  rw [← Real.norm_eq_abs, ← add_sub_add_left_eq_sub L A v]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x _
  rw [Real.norm_eq_abs, abs_of_nonneg (ht.nonneg x)]
  exact ht.bounded x

/-- Replacing signed travel by the tilt costs B times the endpoint
error. Sampling at the start costs K times half the squared tilt. -/
theorem arc_integral (a : Arc) :
    (∫ z, a.cuts.indicator h z ∂unitPeriod) ≤
      |a.tilt| * h a.start + K * a.tilt ^ 2 / 2 + B * |a.travel - a.tilt| := by
  refine (projected_integral _ _ ht.continuous ht.nonneg ht.periodic).trans ?_
  refine le_trans ?_ (ht.travel_estimate a.start a.tilt a.travel)
  rw [integral_Icc_eq_integral_Ioc, ← Arc.finish]
  rcases le_total a.start a.finish with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, ← intervalIntegral.integral_of_le hle]
    exact le_abs_self _
  · rw [min_eq_right hle, max_eq_left hle, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_symm a.finish a.start, abs_neg]
    exact le_abs_self _

end Test
end SquarePacking.Deficiency.Ordered
