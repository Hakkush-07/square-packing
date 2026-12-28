module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LineTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Length and variation costs of the two masks

The truncated second moment pays for their combined support. The rate
of the original signed line pays for their common variation majorant.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {f g w : ℝ → ℝ} {x a b T η ε σ τ : ℝ}

def maskRate (h : ℝ) (w : ℝ → ℝ) (t : ℝ) := (4 / h) * w t

structure SignMasks (f w : ℝ → ℝ) (h B C : ℝ) : Prop where
  pos : Mask (mask h f) (maskRate h w)
  neg : Mask (mask h (-f)) (maskRate h w)
  disjoint : ∀ t, mask h f t + mask h (-f) t ≤ 1
  size : volume {t | h / 2 ≤ |f t|} ≤ ENNReal.ofReal B
  positive : mass (mask h f) ≤ ENNReal.ofReal B
  negative : mass (mask h (-f)) ≤ ENNReal.ofReal B
  variation : mass (maskRate h w) ≤ ENNReal.ofReal C

private theorem mask_volume {h : ℝ} (ph : 0 < h) (cf : Continuous f) :
    mass (mask h f) ≤ volume {t | h / 2 ≤ |f t|} := by
  let S := {t | h / 2 ≤ |f t|}
  have ms : MeasurableSet S := measurableSet_le measurable_const cf.abs.measurable
  have r : (∫⁻ t, S.indicator (fun _ => (1 : ℝ≥0∞)) t) = volume S := by
    rw [lintegral_indicator ms,setLIntegral_const,one_mul]
  refine le_trans (lintegral_mono ?_) r.le
  intro t
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ramp_range _).2
  have u := (le_abs_self (f t)).trans (le_of_not_ge ht)
  change ENNReal.ofReal (mask h f t) ≤ _
  rw [mask,ramp,max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u)
    (by positivity)),min_eq_right zero_le_one,ENNReal.ofReal_zero]
  exact zero_le

theorem LineData.masks {L : ℝ} (r : LineData f g w x a b T η ε σ τ L)
    (px : 0 < x) (ph : 0 < η) (ps : 0 < σ) :
    SignMasks f w (η / x ^ 12) (4 * σ / η ^ 2 * x ^ 24) (4 * T / η) := by
  let h := η / x ^ 12
  have p : 0 < h := by unfold h; positivity
  let S := {t | h / 2 ≤ |f t|}
  have size : volume S ≤ ENNReal.ofReal (4 * σ / η ^ 2 * x ^ 24) := by
    have ms : MeasurableSet S := measurableSet_le measurable_const r.rate.cont.abs.measurable
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
      (by positivity : 0 < (h / 2) ^ 2)).ne' ENNReal.ofReal_ne_top).mp
    rw [← setLIntegral_const,← ENNReal.ofReal_mul (by positivity),
      show (h / 2) ^ 2 * (4 * σ / η ^ 2 * x ^ 24) = σ by unfold h; field_simp; ring]
    refine le_trans ?_ r.low
    unfold smallMoment
    refine le_trans ?_ (setLIntegral_le_lintegral S _)
    exact setLIntegral_mono' ms fun t ht => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) (le_min (le_trans ht (r.magnitude t)) (by linarith)) _)
  obtain ⟨p1,p2,n⟩ := opposite_masks p r.rate.cont r.rate.int r.rate.nn r.rate.step
  refine ⟨p1,p2,n,size,(mask_volume p r.rate.cont).trans size,
    (mask_volume p r.rate.cont.neg).trans ?_,?_⟩
  · simpa only [Pi.neg_apply,abs_neg] using size
  unfold mass maskRate
  rw [← ofReal_integral_eq_lintegral_ofReal p1.slope (ae_of_all _ p1.nn),integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left r.rate.bound (by positivity : 0 ≤ 4 / (η / x ^ 12))).trans
    (by field_simp; exact le_rfl)

end SquarePacking.WastedSpace.SharpWaste.Spans
