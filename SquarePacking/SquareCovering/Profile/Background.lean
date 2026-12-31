module

public import SquarePacking.SquareCovering.Profile.Grid
public import SquarePacking.SquareCovering.Rigidity.Current.OwnerEquation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The affine test on the upright grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


variable {L A : ℝ} {b : Point → ℝ}

def line (L y : ℝ) : ℂ := gridPhase y + frequency 1 * gridPhase y * ↑(y-L)

def background (L : ℝ) (p : Point) := (line L p.2).re

theorem line_cont (L) : Continuous (line L) := by
  unfold line
  have := continuous_gridPhase
  fun_prop

theorem bg_cont (L) : Continuous (background L) :=
  Complex.continuous_re.comp ((line_cont L).comp continuous_snd)

theorem bg_le (hl : 1 ≤ L) {p : Point} (h : |p.2 - L| ≤ 3 * L) :
    |background L p| ≤ 25 * L := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, norm_gridPhase, frequency_norm, Complex.norm_real, Real.norm_eq_abs]
  linarith only [hl, h, mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (p.2-L))]

theorem bg_integral (hl : 0 ≤ L) : (∫ p in rect L L, background L p) = L ^ 2 := by
  have d (y : ℝ) : HasDerivAt (fun z : ℝ => gridPhase z * ↑(z-L)) (line L y) y := by
    have k := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_id' y).sub_const L)
    have e := (wave_deriv 0 y).mul k
    simpa only [wave, Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one,
      line, add_comm] using! e
  have w : (∫ y in Icc 0 L, line L y) = (L : ℂ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
        ((line_cont L).intervalIntegrable _ _)]
    simp
  have r : (∫ y in Icc 0 L, (line L y).re) = L := by
    have i : IntegrableOn (line L) (Icc 0 L) :=
      (line_cont L).continuousOn.integrableOn_compact isCompact_Icc
    exact (integral_re i).trans (by rw [w]; rfl)
  have e := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun _ => (1 : ℝ)) (fun y => (line L y).re) (Icc 0 L) (Icc 0 L)
  rw [r, setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero, max_eq_left hl] at e
  simpa only [rect, background, Measure.volume_eq_prod, one_mul, mul_one, sq] using e

private def shift : Point := (0, 1/2)

private theorem half : gridPhase (1/2) = -1 := by
  simpa [halfSide] using gridPhase_halfSide 0

private theorem cancel (L : ℝ) (p : Point) :
    background L (p-shift) + background L (p- -shift) = -2 * background L p := by
  have a : gridPhase (p.2-1/2) = -gridPhase p.2 := by
    have e := gridPhase_add (p.2-1/2) (1/2)
    rw [sub_add_cancel, half, mul_neg_one] at e
    rw [e, neg_neg]
  have e : line L (p.2-1/2) + line L (p.2+1/2) = -2 * line L p.2 := by
    unfold line
    rw [a, gridPhase_add, half]
    push_cast
    ring
  change (line L (p.2-1/2)).re + (line L (p.2- -(1/2))).re = -2 * (line L p.2).re
  rw [sub_neg_eq_add, ← Complex.add_re, e]
  simp

theorem bg_int (hl : 1 ≤ L) (mb : Measurable b) (bb : ∀ p, |b p| ≤ 1) :
    IntegrableOn (fun p => b p * background L p) (rect L L) := by
  refine IntegrableOn.of_bound (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    (mb.mul (bg_cont L).measurable).aestronglyMeasurable (25 * L) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (bb p)).trans (bg_le hl (by
    rw [abs_le]; constructor <;> linarith only [hp.2.1, hp.2.2, hl]))

/-- Two opposite half-unit shifts annihilate an affine amplitude.
Only the change of the angle cutoff is charged. -/
theorem bg_shift (hl : 1 ≤ L) (mb : Measurable b) (bb : ∀ p, |b p| ≤ 1)
    (off : ∀ p, p ∉ rect L L → b p = 0) (move : Moves b A) :
    (∫ p in rect L L, b p * background L p) ≤ 25 * L * A := by
  let U p := b p * background L p
  have free (p) (hp : p ∉ rect L L) : U p = 0 := by simp [U, off p hp]
  have hi : Integrable U := (integrableOn_iff_integrable_of_support_subset
    (s := rect L L) (fun p h => by_contra fun hp => h (free p hp))).mp (bg_int hl mb bb)
  let : (volume : Measure Point).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  let H (w p : Point) := U (p-w) - b p * background L (p-w)
  have step (w : Point) (hw : ‖w‖ ≤ 1) : Cost (H w) (25 * L * A) := by
    have k := move 1 (by norm_num) w (by simpa using hw)
    rw [Nat.cast_one, one_mul] at k
    have mg : Measurable (H w) := by
      have := (bg_cont L).measurable
      unfold H U
      fun_prop
    apply Cost.of_le mg.aestronglyMeasurable (k.int.norm.const_mul (25 * L)) _
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left k.le (by linarith))
    apply ae_of_all
    intro p
    change ‖b (p-w) * _ - b p * _‖ ≤ 25 * L * ‖b (p-w) - b p‖
    rw [← sub_mul, norm_mul, mul_comm]
    by_cases e : b (p-w) - b p = 0
    · simp [e]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    apply bg_le hl
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hw
    rw [Prod.snd_sub, abs_le]
    by_cases inside : p ∈ rect L L
    · constructor <;> linarith only
        [inside.2.1, inside.2.2, hl, (abs_le.mp hw.2).1, (abs_le.mp hw.2).2]
    have near : p-w ∈ rect L L := by
      by_contra no
      exact e (by rw [off p inside, off _ no, sub_zero])
    rw [← Prod.snd_sub]
    constructor <;> linarith only [near.2.1, near.2.2, hl]
  have sw : ‖shift‖ ≤ 1 := by norm_num [shift, Prod.norm_def, Real.norm_eq_abs]
  have bill := (step shift sw).add (step (-shift) (by rwa [norm_neg]))
  have eq (p) : H shift p + H (-shift) p = U (p-shift) + U (p- -shift) + 2 * U p := by
    unfold H
    have k := congrArg (b p * ·) (cancel L p)
    unfold U at *
    linarith only [k]
  have le := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((norm_integral_le_integral_norm _).trans bill.le))
  simp_rw [eq] at le
  have ia : Integrable (fun p => U (p-shift) + U (p- -shift)) :=
    (hi.comp_sub_right _).add (hi.comp_sub_right _)
  rw [integral_add ia (hi.const_mul 2),
    integral_add (hi.comp_sub_right _) (hi.comp_sub_right _), integral_sub_right_eq_self,
    integral_sub_right_eq_self, integral_const_mul] at le
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero free]
  change (∫ p, U p) ≤ _
  have z := (integral_nonneg (f := fun p => ‖H shift p + H (-shift) p‖)
    fun p => norm_nonneg _).trans bill.le
  linarith only [le, z]

end SquarePacking.SquareCovering.Profile
