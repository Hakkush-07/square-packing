module

public import SquarePacking.WastedSpace.Transition.Masks
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation when a tilted slice misses part of a period -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Real

def axis := Icc (-(1 / 2 : ℝ)) (1 / 2)

theorem axis_length : volume.real axis = 1 := by
  norm_num [axis, measureReal_def, volume_Icc]

variable {r d : ℝ} {a : ℝ → ℝ}

/-- A slice of length c misses a length 1-c of one period. Its absolute
mass is small even if the whole slit falls inside that slice. -/
theorem slice (hr : 0 ≤ r) (hu : r ≤ 1 / 2) {c : ℝ} (lo : 1 / 2 ≤ c) (up : c ≤ 1) (x : ℝ) :
    |∫ u in axis, signal r (x + c * u)| ≤ 2 * (1 - c) ∧
    (∫ u in axis, |signal r (x + c * u)|) ≤ 4 * r := by
  have cp : 0 < c := by linarith
  let l := x + c * (-(1 / 2))
  let h := x + c * (1 / 2)
  have len : h = l + c := by unfold h l; ring
  have lh : l ≤ h := by linarith
  have eh : h ≤ l + 1 := by linarith
  have sub (f : ℝ → ℝ) :
      (∫ u in axis, f (x + c * u)) = (∫ u in l..h, f u) / c := by
    rw [axis, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_add_mul f cp.ne', smul_eq_mul, ← div_eq_inv_mul]
  have hi (u v : ℝ) : IntervalIntegrable (signal r) volume u v :=
    intervalIntegrable_const.sub (intervalIntegrable_retainedWeight r u v)
  have per := signal_period hr hu l
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : l ≤ l + 1),
    ← intervalIntegral.integral_of_le (by linarith : l ≤ l + 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi l h) (hi h _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi l h).abs (hi h _).abs] at per
  have loss : |∫ u in h..l + 1, signal r u| ≤ 1 - c := by
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_integral_norm eh).trans
    refine le_trans (b := ∫ _ in h..l + 1, (1 : ℝ)) ?_ ?_
    · apply intervalIntegral.integral_mono_on eh (hi h _).norm intervalIntegrable_const
      intro u _
      simpa only [Real.norm_eq_abs] using signal_abs hu u
    rw [intervalIntegral.integral_const, smul_eq_mul]
    linarith
  have nn : 0 ≤ ∫ u in h..l + 1, |signal r u| :=
    intervalIntegral.integral_nonneg eh fun _ _ => abs_nonneg _
  rw [sub (signal r), sub (fun u => |signal r u|), abs_div, abs_of_pos cp,
    div_le_iff₀ cp, div_le_iff₀ cp]
  constructor
  · have eq := eq_neg_of_add_eq_zero_left per.1
    rw [eq, abs_neg]
    linarith only [loss, mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr up)]
  linarith only [per.2, nn, mul_le_mul_of_nonneg_right lo hr]

/-- First freeze only across the slice. The remaining constant error
multiplies its signed integral, which is quadratic in the tilt. -/
theorem slice_mask (ha : Mask d a) (hd : 0 ≤ d) (hr : 0 ≤ r) (hu : r ≤ 1 / 2)
    {c s θ : ℝ} (lo : 1 / 2 ≤ c) (up : c ≤ 1) (sn : |s| ≤ θ) (cos : 2 * (1 - c) ≤ θ ^ 2)
    (x y z : ℝ) (near : |y - z| ≤ 1) :
    |∫ u in axis, signal r (x + c * u) * (a (y + s * u) - a z)| ≤
      d * (3 * θ ^ 2 + 2 * r ^ 2) := by
  let f := fun u => signal r (x + c * u)
  have si : IntegrableOn f axis := by
    have m : Measurable f := (measurable_const.sub (measurable_weight r)).comp
      (show Continuous (fun u => x + c * u) by fun_prop).measurable
    exact IntegrableOn.of_bound measure_Icc_lt_top m.aestronglyMeasurable 1
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact signal_abs hu _)
  have eq (u : ℝ) : f u * (a (y + s * u) - a z) =
      f u * (a (y + s * u) - a y) + f u * (a y - a z) := by ring
  have cont : Continuous fun u => a (y + s * u) - a y :=
    ((ha.cont hd).comp (show Continuous (fun u => y + s * u) by fun_prop)).sub continuous_const
  change |∫ u in axis, f u * (a (y + s * u) - a z)| ≤ _
  simp_rw [eq]
  rw [integral_add (si.mul_continuousOn cont.continuousOn isCompact_Icc)
    (si.mul_const (a y - a z)), integral_mul_const]
  obtain ⟨small,area⟩ := slice hr hu lo up x
  have pos := (abs_nonneg s).trans sn
  have err : |∫ u in axis, f u * (a (y + s * u) - a y)| ≤ 4 * r * (d * θ) := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    refine le_trans (b := ∫ u in axis, |f u| * (d * θ)) ?_ ?_
    · refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (si.abs.mul_const _) ((ae_restrict_mem measurableSet_Icc).mono fun u h => ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((ha.slope _ _).trans ?_) (abs_nonneg _)
      rw [add_sub_cancel_left, abs_mul]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)).trans sn) hd
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right area (by positivity)
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have base := (ha.slope y z).trans (mul_le_of_le_one_right hd near)
  have cost := mul_le_mul (small.trans cos) base (abs_nonneg _) (sq_nonneg _)
  unfold f at *
  linarith only [cost, err, mul_nonneg hd (sq_nonneg (r - θ))]

end SquarePacking.WastedSpace.Transition
