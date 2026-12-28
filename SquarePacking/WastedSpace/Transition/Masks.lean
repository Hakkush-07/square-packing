module

public import SquarePacking.WastedSpace.Transition.SlitTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One-dimensional cancellation for variable masks -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

/-- The slope parameter is the reciprocal of the transition width. -/
structure Mask (d : ℝ) (a : ℝ → ℝ) : Prop where
  range : ∀ x, a x ∈ Icc (0 : ℝ) 1
  slope : ∀ x y, |a x - a y| ≤ d * |x - y|

variable {d r : ℝ} {a : ℝ → ℝ}

theorem Mask.cont (h : Mask d a) (hd : 0 ≤ d) : Continuous a := by
  apply LipschitzWith.continuous (K := ⟨d,hd⟩)
  exact LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq]; exact h.slope x y

theorem integrable_signal (r x y : ℝ) : IntegrableOn (signal r) (Icc x y) := by
  rcases le_total x y with le | ge
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le le).mp
      (intervalIntegrable_const.sub (intervalIntegrable_retainedWeight r x y))
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ge).mp
    (intervalIntegrable_const.sub (intervalIntegrable_retainedWeight r y x))).mono_set
      (Icc_subset_Icc ge ge)

theorem signal_period (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (x : ℝ) :
    (∫ t in Icc x (x + 1), signal r t) = 0 ∧
    (∫ t in Icc x (x + 1), |signal r t|) = 2 * r := by
  have per : Function.Periodic (retainedWeight r) 1 :=
    fun t => by simp [retainedWeight, Int.fract_add_one]
  have eq : ∫ t in x..x + 1, retainedWeight r t = 1 := by
    rw [per.intervalIntegral_add_eq x 0, zero_add, integral_retainedWeight_one hr (by linarith)]
  have hi := intervalIntegrable_retainedWeight r x (x + 1)
  have form : (fun t => |signal r t|) = fun t => 1 - (1 - 2 * r) * retainedWeight r t := by
    ext t
    unfold signal retainedWeight
    split
    · have den : 0 < 1 - r := by linarith
      have big : 1 ≤ (1 - r)⁻¹ := (one_le_inv₀ den).mpr (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr big)]
      field_simp
      ring
    · simp
  rw [form, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : x ≤ x + 1),
    ← intervalIntegral.integral_of_le (by linarith : x ≤ x + 1)]
  unfold signal
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const_mul, eq, intervalIntegral.integral_const, smul_eq_mul]
  constructor <;> ring

theorem signal_board (k : ℕ) (hr : 0 ≤ r) (hu : r ≤ 1 / 2) :
    (∫ t in Icc 0 (k + r), signal r t) = r := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  unfold signal
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegrable_retainedWeight r _ _), integral_retainedWeight k hr (by linarith),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem Mask.period (h : Mask d a) (hd : 0 ≤ d) (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (x : ℝ) :
    |∫ t in Icc x (x + 1), signal r t * a t| ≤ 2 * r * d := by
  have si := integrable_signal r x (x + 1)
  have fi := si.mul_continuousOn (h.cont hd).continuousOn isCompact_Icc
  obtain ⟨zero,area⟩ := signal_period hr hu x
  have sub : (∫ t in Icc x (x + 1), signal r t * a t) =
      ∫ t in Icc x (x + 1), signal r t * (a t - a x) := by
    simp only [mul_sub, integral_sub fi (si.mul_const (a x)), integral_mul_const, zero,
      zero_mul, sub_zero]
  rw [sub, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine le_trans (b := ∫ t in Icc x (x + 1), |signal r t| * d) ?_ ?_
  · refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (si.abs.mul_const d)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (h.slope t x).trans (mul_le_of_le_one_right hd
      (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  rw [integral_mul_const, area]

theorem Mask.board (h : Mask d a) (hd : 0 ≤ d) (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (k : ℕ) :
    |∫ t in Icc 0 (k + r), signal r t * a t| ≤ (k : ℝ) * (2 * r * d) + r := by
  let f (t : ℝ) := signal r t * a t
  have hi (x y : ℝ) : IntervalIntegrable f volume x y :=
    (intervalIntegrable_const.sub (intervalIntegrable_retainedWeight r x y)).mul_continuousOn
      (h.cont hd).continuousOn
  have part : |∫ t in (k : ℝ)..k + r, f t| ≤ r := by
    rw [intervalIntegral.integral_of_le (by linarith : (k : ℝ) ≤ k + r), ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    refine le_trans (b := ∫ _ in Ioc (k : ℝ) (k + r), (1 : ℝ)) ?_ ?_
    · apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrableOn_const measure_Ioc_lt_top.ne)
      refine ae_of_all _ fun x => ?_
      unfold f
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.range x).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h.range x).2).trans (signal_abs hu x)
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc, add_sub_cancel_left,
      ENNReal.toReal_ofReal hr, smul_eq_mul, mul_one]
  have split := intervalIntegral.sum_integral_adjacent_intervals
    (a := (Nat.cast : ℕ → ℝ)) (n := k) (fun _ _ => hi _ _)
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at split
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  change |∫ t in (0 : ℝ)..k + r, f t| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k) (hi k (k + r)), ← split]
  apply (abs_add_le ..).trans
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_) part
  refine le_trans (b := ∑ _i ∈ Finset.range k, 2 * r * d) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  rw [intervalIntegral.integral_of_le (by linarith : (i : ℝ) ≤ i + 1),
    ← integral_Icc_eq_integral_Ioc]
  exact h.period hd hr hu _

end SquarePacking.WastedSpace.Transition
