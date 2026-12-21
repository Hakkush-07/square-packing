module

public import SquarePacking.CubePacking.SquareSections.IntegratedArea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Affine supports from truncating the integration interval

The active interval at a support point stays fixed during evaluation.
An empty interval is allowed, including at a knot with zero tilt.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.CubePacking.SquareSections


def planeSupport (j : Plane) (u x c : ℝ) : ℝ :=
  2 * u * (height j - x) - c * u ^ 2

private theorem affine_integral (j : Plane) {u : ℝ} (hu : 0 ≤ u) (x c : ℝ) :
    2 * (∫ v in Ioc (0 : ℝ) u, height j - x - c * v) = planeSupport j u x c := by
  rw [← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  unfold planeSupport
  ring

theorem planeSupport_le (j : Plane) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (x c : ℝ) :
    planeSupport j u x c ≤ 2 * moment j (x,c) := by
  rw [← affine_integral j hu.1, moment, integral_Icc_eq_integral_Ioc]
  have hi : IntegrableOn (ramp j (x,c)) (Ioc 0 1) volume :=
    (show Continuous (ramp j (x,c)) by unfold ramp; fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have sub : Ioc 0 u ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc le_rfl hu.2
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ =>
    le_max_right ..) (Filter.Eventually.of_forall sub))
  apply integral_mono _ (hi.mono_set sub) (fun _ => le_max_left ..)
  exact (show Continuous (fun v => height j-x-c * v) by fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem planeSupport_eq (j : Plane) {u x c : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (onPart : ∀ v ∈ Ioc (0 : ℝ) u, 0 ≤ height j - x - c * v)
    (offPart : ∀ v ∈ Ioc u 1, height j - x - c * v ≤ 0) :
    planeSupport j u x c = 2 * moment j (x,c) := by
  rw [← affine_integral j hu.1, moment, integral_Icc_eq_integral_Ioc]
  have hi : IntegrableOn (ramp j (x,c)) (Ioc 0 1) volume :=
    (show Continuous (ramp j (x,c)) by unfold ramp; fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have right : (∫ v in Ioc u 1, ramp j (x,c) v) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro v hv
    exact max_eq_right (offPart v hv)
  have hd : Disjoint (Ioc 0 u) (Ioc u 1) :=
    disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
  have sum := setIntegral_union hd
    measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc le_rfl hu.2))
    (hi.mono_set (Ioc_subset_Ioc hu.1 le_rfl))
  rw [Ioc_union_Ioc_eq_Ioc hu.1 hu.2, right, add_zero] at sum
  rw [sum]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun v hv => (max_eq_left (onPart v hv)).symm

end SquarePacking.CubePacking.SquareSections
