module

public import SquarePacking.WastedSpace.SharpWaste.Charging.SmoothPrice
public import SquarePacking.WastedSpace.SharpWaste.Charging.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Translation of the weighted section in a smooth interval

Fubini is used on a compact rectangle of offsets and times.
The global majorant need only be integrable.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

open Filter

variable {v f g : Point → ℝ} {w : ℝ → ℝ} {s a D M l r : ℝ}

def bill (g : Point → ℝ) (t : ℝ) := ∫ x, g (x, t)

theorem bill_int (ig : Integrable g) : Integrable (bill g) ∧ (∫ t, bill g t) = ∫ p, g p := by
  rw [Measure.volume_eq_prod] at ig
  exact ⟨ig.integral_prod_right, (integral_prod_symm g ig).symm⟩

theorem wall_change (F : TransverseFlow v s) (hv : Continuous v) (a : ℝ)
    (hf : ContDiff ℝ 1 f) (W : SectionWeight w D M)
    (ig : Integrable g) (ng : ∀ p, 0 ≤ g p) (lr : l ≤ r)
    (paid : ∀ t ∈ Icc l r, ∀ x ∈ Icc 0 D, w x ≠ 0 →
      |fderiv ℝ f (F.position t a + x, t) (v (F.position t a, t), 1)| ≤
        g (F.position t a + x, t)) :
    M * |wallMean F a w D M f r - wallMean F a w D M f l| ≤ ∫ t in Icc l r, bill g t := by
  let q (x t : ℝ) := (F.position t a + x, t)
  let V (t) := (v (F.position t a, t), (1:ℝ))
  let d (x t : ℝ) := fderiv ℝ f (q x t) (V t)
  let h (z : Point) := w z.1 * |d z.1 z.2|
  have cp : Continuous (Function.uncurry q) :=
    (((F.continuous_trajectory a).comp continuous_snd).add continuous_fst).prodMk continuous_snd
  have cv : Continuous V :=
    (hv.comp ((F.continuous_trajectory a).prodMk continuous_id')).prodMk continuous_const
  have cd : Continuous (Function.uncurry d) :=
    ((hf.continuous_fderiv one_ne_zero).comp cp).clm_apply (cv.comp continuous_snd)
  have ch : Continuous h := (W.cont.comp continuous_fst).mul cd.abs
  have ih : Integrable h ((volume.restrict (Icc 0 D)).prod (volume.restrict (Icc l r))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact ch.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have cf (t) : IntegrableOn (fun x => w x * f (F.position t a + x, t)) (Icc 0 D) :=
    (W.cont.mul (hf.continuous.comp
      ((continuous_const.add continuous_id').prodMk continuous_const))).integrableOn_Icc
  unfold wallMean weightedMean
  rw [← sub_div,abs_div,abs_of_pos W.pos,mul_div_cancel₀ _ W.pos.ne',← integral_sub (cf r) (cf l)]
  apply abs_integral_le_integral_abs.trans
  apply le_trans (b := ∫ p, h p ∂((volume.restrict (Icc 0 D)).prod (volume.restrict (Icc l r))))
  · rw [integral_prod h ih]
    apply setIntegral_mono_on ((cf r).sub (cf l)).abs ih.integral_prod_left measurableSet_Icc
    intro x hx
    have der (t : ℝ) : HasDerivAt (fun y => f (q x y)) (d x t) t :=
      (hf.differentiable_one _).hasFDerivAt.comp_hasDerivAt t
        (show HasDerivAt (q x) (V t) t from
          ((F.velocity t a).add_const x).prodMk (hasDerivAt_id' _))
    have ct : Continuous (d x) := cd.comp (continuous_const.prodMk continuous_id')
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      (ct.intervalIntegrable (μ := volume) l r)
    rw [intervalIntegral.integral_of_le lr,← integral_Icc_eq_integral_Ioc] at eq
    change |w x * f (q x r) - w x * f (q x l)| ≤ ∫ t in Icc l r, w x * |d x t|
    rw [← mul_sub,abs_mul,abs_of_nonneg (W.bound x hx).1,← eq,integral_const_mul]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (W.bound x hx).1
  rw [integral_prod_symm h ih]
  apply integral_mono_ae ih.integral_prod_right (bill_int ig).1.integrableOn
  rw [Measure.volume_eq_prod] at ig
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae ig.prod_left_ae]
    with t ht it
  let z := F.position t a
  have iy : Integrable (fun x => g (z + x, t)) :=
    (measurePreserving_add_left volume z).integrable_comp_of_integrable it
  unfold bill
  rw [← integral_add_left_eq_self (fun x => g (x, t)) z]
  apply le_trans _ (setIntegral_le_integral (s := Icc 0 D) iy (ae_of_all _ fun _ => ng _))
  apply setIntegral_mono_on (ch.comp (continuous_id'.prodMk continuous_const)).integrableOn_Icc
    iy.integrableOn measurableSet_Icc
  intro x hx
  change w x * |d x t| ≤ _
  by_cases m : w x = 0
  · rw [m, zero_mul]; exact ng _
  exact (mul_le_of_le_one_left (abs_nonneg _) (W.bound x hx).2).trans (paid t ht x hx m)

end SquarePacking.WastedSpace.SharpWaste.Charging
