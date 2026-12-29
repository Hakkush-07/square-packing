module

public import SquarePacking.Deficiency.Ordered
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sawtooth averages for neighboring rows

If p is the offset, the difference of the sawteeth is p or p−1.
Its absolute value is therefore affine in the difference, with mean
2p(1−p). This retains the small factor at either short overlap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered

theorem saw_abs (z w : ℝ) : |saw z w| ≤ 1 / 2 := by
  unfold saw
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg (w - z), Int.fract_lt_one (w - z)]

theorem saw_integrable (w : ℝ) : Integrable (fun z => saw z w) unitPeriod := by
  have m : Measurable (fun z => saw z w) :=
    (measurable_const.sub measurable_id').fract.sub measurable_const
  exact (integrable_const (1 / 2 : ℝ)).mono' m.aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (saw_abs z w))

theorem mean_const (a : ℝ) : (∫ _z, a ∂unitPeriod) = a := by
  simp [unitPeriod, Real.volume_real_Ioc]

theorem saw_mean (w : ℝ) : (∫ z, saw z w ∂unitPeriod) = 0 := by
  let f := fun x : ℝ => Int.fract x - 1 / 2
  have per : Function.Periodic f 1 := fun x => by simp [f]
  change (∫ z in Ioc (0 : ℝ) 1, f (w - z)) = 0
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left,
    sub_zero]
  have e := per.intervalIntegral_add_eq (w - 1) 0
  rw [zero_add, sub_add_cancel] at e
  rw [e, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ico_eq_integral_Ioc]
  have eq (x) (hx : x ∈ Ico (0 : ℝ) 1) : f x = x - 1 / 2 := by
    exact congrArg (· - 1 / 2) (Int.fract_eq_self.mpr hx)
  rw [setIntegral_congr_fun measurableSet_Ico eq, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub
      (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

theorem saw_shift (z w v : ℝ) :
    let p := Int.fract (w - v)
    |saw z w - saw z v| = (2 * p - 1) * (saw z w - saw z v) + 2 * p * (1 - p) := by
  intro p
  have h := Int.fract_add_eq_or (w - v) (v - z)
  rw [show w - v + (v - z) = w - z by ring] at h
  rcases h with h | h
  · have eq : saw z w - saw z v = p := by unfold saw p; linarith
    rw [eq, abs_of_nonneg (Int.fract_nonneg _)]
    ring
  · have eq : saw z w - saw z v = p - 1 := by unfold saw p; linarith
    rw [eq, abs_of_nonpos (sub_nonpos.mpr (Int.fract_lt_one _).le)]
    ring

theorem shift_integral (w v : ℝ) :
    let p := Int.fract (w - v)
    Integrable (fun z => |saw z w - saw z v|) unitPeriod ∧
      (∫ z, |saw z w - saw z v| ∂unitPeriod) = 2 * p * (1 - p) := by
  intro p
  have h : Integrable (fun z => saw z w - saw z v) unitPeriod :=
    (saw_integrable w).sub (saw_integrable v)
  refine ⟨h.abs, ?_⟩
  unfold p
  simp_rw [saw_shift]
  rw [integral_add (h.const_mul _) (integrable_const _), integral_const_mul,
    integral_sub (saw_integrable _) (saw_integrable _), saw_mean, saw_mean, mean_const]
  ring

end SquarePacking.Deficiency.StripCover
