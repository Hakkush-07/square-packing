module

public import SquarePacking.WastedSpace.SharpWaste.TaperPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local oscillation integrated against a moving weight

Move the predicted phase, then charge the weight mismatch at the
second endpoint. Integrating in the displacement variable turns the
translation bounds into a mean oscillation bound.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {w : Point → ℝ} {H Z : Point → ℂ}

theorem weighted_diff_int (iw : Integrable w)
    (mh : Measurable H) (nh : ∀ z, ‖H z‖ = 1) (mz : Measurable Z) (nz : ∀ z, ‖Z z‖ = 1) :
    Integrable (fun z => w z * ‖H z - Z z‖) := by
  refine iw.mul_bdd (mh.sub mz).norm.aestronglyMeasurable (c := 2) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le ..).trans_eq (by rw [nh, nz]; norm_num)

theorem swing_translation (iw : Integrable w) (nw : ∀ z, 0 ≤ w z)
    (mh : Measurable H) (nh : ∀ z, ‖H z‖ = 1) (mz : Measurable Z) (nz : ∀ z, ‖Z z‖ = 1)
    (a : Point) :
    (∫ z, w z * ‖H (z + a) - H z‖) ≤
      2 * (∫ z, w z * ‖H z - Z z‖) + (∫ z, w z * ‖Z z - Z (z + a)‖) +
        2 * ∫ z, |w z - w (z + a)| := by
  let : (volume : Measure Point).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have i := weighted_diff_int iw mh nh mz nz
  have j := weighted_diff_int iw mz nz (Z := fun z => Z (z + a))
    (mz.comp (measurable_id'.add_const a)) (fun _ => nz _)
  have k := integrable_shift i a
  have l := (iw.sub (integrable_shift iw a)).abs
  have h := weighted_diff_int iw (H := fun z => H (z + a))
    (mh.comp (measurable_id'.add_const a)) (fun _ => nh _) mh nh
  have ij : Integrable (fun z => w z * ‖H z - Z z‖ + w z * ‖Z z - Z (z + a)‖) := i.add j
  have kl : Integrable (fun z => w (z + a) * ‖H (z + a) - Z (z + a)‖ +
      2 * |w z - w (z + a)|) := k.add (l.const_mul 2)
  apply (integral_mono h (ij.add kl) ?_).trans
  · simp only [Pi.add_apply]
    have l' : Integrable (fun z => |w z - w (z + a)|) := l
    rw [integral_add ij kl, integral_add i j, integral_add k (l'.const_mul 2),
      integral_const_mul, integral_add_right_eq_self (fun z => w z * ‖H z - Z z‖)]
    apply le_of_eq
    ring
  · intro z
    simp only [Pi.add_apply]
    have sub := norm_sub_le_norm_sub_add_norm_sub (H z) (Z z) (H (z + a))
    have tri := norm_sub_le_norm_sub_add_norm_sub (Z z) (Z (z + a)) (H (z + a))
    rw [norm_sub_rev (Z (z + a))] at tri
    have le := norm_sub_le (H (z + a)) (Z (z + a))
    rw [nh, nz] at le
    have cost := mul_le_mul (le_abs_self (w z - w (z + a))) le (norm_nonneg _) (abs_nonneg _)
    rw [norm_sub_rev (H (z + a)) (H z)]
    linarith only [mul_le_mul_of_nonneg_left sub (nw z), mul_le_mul_of_nonneg_left tri (nw z), cost]

theorem integrated_swing (mw : Measurable w) (iw : Integrable w) (nw : ∀ z, 0 ≤ w z)
    (mh : Measurable H) (nh : ∀ z, ‖H z‖ = 1) {r B : ℝ} (hr : 0 ≤ r)
    (bound : ∀ a : Point, ‖a‖ ≤ r → (∫ z, w z * ‖H (z + a) - H z‖) ≤ B) :
    Integrable (fun z => w z * phaseSwing H z r) ∧
    (∫ z, w z * phaseSwing H z r) ≤ (2 * r) ^ 2 * B := by
  let F := fun p : Point × Point => w p.1 * ‖H (p.1 + p.2) - H p.1‖
  have mf : Measurable F := (mw.comp measurable_fst).mul
    ((mh.comp (measurable_fst.add measurable_snd)).sub (mh.comp measurable_fst)).norm
  have nn (p) : 0 ≤ F p := mul_nonneg (nw _) (norm_nonneg _)
  have bi (d : Point) (hd : d ∈ box 0 r) : (∫ z, F (z, d)) ≤ B := by
    apply bound
    simpa [mem_box_iff, Prod.norm_def, max_le_iff] using hd
  have ic : IntegrableOn (fun _ => B) (box 0 r) :=
    integrableOn_const (compact_box _ _).measure_ne_top
  have iF : Integrable F (volume.prod (volume.restrict (box 0 r))) := by
    apply (integrable_prod_iff' mf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun d => weighted_diff_int iw (H := fun z => H (z + d))
      (mh.comp (measurable_id'.add_const d)) (fun _ => nh _) mh nh,
      ic.mono' mf.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_box 0 r)] with d hd
    simp only [Real.norm_of_nonneg (nn _), Real.norm_of_nonneg
      (integral_nonneg (fun z => nn (z, d)))]
    exact bi d hd
  have eq : (fun z => w z * phaseSwing H z r) = fun z => ∫ d in box 0 r, F (z,d) := by
    funext z
    rw [phaseSwing, integral_box_translate, ← integral_const_mul]
  rw [eq]
  refine ⟨iF.integral_prod_left, ?_⟩
  rw [← integral_prod F iF, integral_prod_symm F iF]
  apply (setIntegral_mono_on iF.integral_prod_right ic (measurableSet_box 0 r) bi).trans_eq
  rw [setIntegral_const, area_box 0 hr, smul_eq_mul]

end SquarePacking.WastedSpace.SharpWaste
