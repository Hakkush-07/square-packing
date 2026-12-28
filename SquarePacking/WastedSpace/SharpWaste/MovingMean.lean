module

public import SquarePacking.WastedSpace.SharpWaste.Translations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost of replacing a smooth field by its moving mean

Integrate the fundamental theorem along each segment joining the center
to a point in the square. The full-plane displacement cost is bounded
by the half-side times the integral of the derivative bound.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {f w : Point → ℝ}

theorem displacement (hf : ContDiff ℝ 1 f) (hw : Integrable w)
    (grad : ∀ p, ‖fderiv ℝ f p‖ ≤ w p) (d : Point) :
    Integrable (fun z => |f z - f (z + d)|) ∧
    (∫ z, |f z - f (z + d)|) ≤ ‖d‖ * ∫ p, w p := by
  let g := directionalCost f d
  have cg : Continuous g := continuous_directionalCost hf d
  have ng (p) : 0 ≤ g p := abs_nonneg _
  have bound (p) : g p ≤ ‖d‖ * w p := by
    rw [mul_comm]
    exact ((fderiv ℝ f p).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (grad p) (norm_nonneg _))
  have ig : Integrable g := (hw.const_mul ‖d‖).mono' cg.aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (ng p)]; exact bound p)
  obtain ⟨it, cost⟩ := integral_translates (volume.restrict (Icc (0 : ℝ) 1))
    (d := fun t => t • d) (measurable_id'.smul_const d) cg.measurable ig
  have step (z : Point) : |f z - f (z + d)| ≤ ∫ t in Icc (0 : ℝ) 1, g (z + t • d) := by
    have der (t : ℝ) : HasDerivAt (fun s : ℝ => z + s • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add z
    simpa only [zero_smul, one_smul, add_zero] using
      segment_bound (s := fun t : ℝ => z + t • d) hf
      (continuous_const.add (continuous_id'.smul continuous_const)) der
      (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) (right_mem_Icc.mpr (by norm_num))
  have int : Integrable (fun z => |f z - f (z + d)|) :=
    it.mono' (hf.continuous.sub (hf.continuous.comp
      (continuous_id'.add continuous_const))).abs.aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact step z)
  rw [measureReal_restrict_apply_univ, Real.volume_real_Icc, sub_zero,
    max_eq_left zero_le_one, one_mul] at cost
  refine ⟨int, (integral_mono int it step).trans (cost.trans_le ?_)⟩
  rw [← integral_const_mul]
  exact integral_mono ig (hw.const_mul ‖d‖) bound

private theorem mean_difference (hf : Continuous f) {r : ℝ} (hr : 0 < r) (z : Point) :
    |f z - boxMean z r f| ≤ (∫ d in box 0 r, |f z - f (z + d)|) / (2 * r) ^ 2 := by
  have hp : 0 < (2 * r) ^ 2 := by positivity
  have cmp := abs_integral_le_integral_abs
    (μ := volume.restrict (box 0 r)) (f := fun d => f z - f (z + d))
  rw [integral_sub (integrableOn_box continuous_const 0 r)
    (integrableOn_box (h := fun d => f (z + d))
      (hf.comp (continuous_const.add continuous_id')) 0 r),
    setIntegral_const, area_box 0 hr.le, smul_eq_mul] at cmp
  conv_lhs =>
    rw [boxMean, integral_box_translate, ← mul_div_cancel_left₀ (f z) hp.ne', ← sub_div,
      abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right cmp hp.le

/-- Full-plane L¹ cost, with no integrability assumption on the field itself. -/
theorem integral_mean_error (hf : ContDiff ℝ 1 f) (hw : Integrable w)
    (grad : ∀ p, ‖fderiv ℝ f p‖ ≤ w p) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => |f z - boxMean z r f|) ∧
    (∫ z, |f z - boxMean z r f|) ≤ r * ∫ p, w p := by
  let B := box 0 r
  let G := fun q : Point × Point => |f q.1 - f (q.1 + q.2)|
  let A := r * ∫ p, w p
  have mg : StronglyMeasurable G := ((hf.continuous.comp continuous_fst).sub
    (hf.continuous.comp (continuous_fst.add continuous_snd))).abs.stronglyMeasurable
  have nn (q) : 0 ≤ G q := abs_nonneg _
  have bound (d) (hd : d ∈ B) : (∫ z, G (z, d)) ≤ A := by
    apply (displacement hf hw grad d).2.trans
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun p => (norm_nonneg _).trans (grad p))
    simpa [B, mem_box_iff, Prod.norm_def, max_le_iff] using hd
  have ic : IntegrableOn (fun _ => A) B := integrableOn_const (compact_box 0 r).measure_ne_top
  have iG : Integrable G (volume.prod (volume.restrict B)) := by
    apply (integrable_prod_iff' mg.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun d => (displacement hf hw grad d).1,
      ic.mono' mg.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_box 0 r)] with d hd
    simp only [Real.norm_of_nonneg (nn _), Real.norm_of_nonneg
      (integral_nonneg (fun z => nn (z, d)))]
    exact bound d hd
  have idiv := iG.integral_prod_left.div_const ((2 * r) ^ 2)
  have cmp := mean_difference hf.continuous hr
  have int : Integrable (fun z => |f z - boxMean z r f|) :=
    idiv.mono' (hf.continuous.sub (continuous_boxMean hf.continuous r)).abs.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact cmp z)
  refine ⟨int, (integral_mono int idiv cmp).trans ?_⟩
  rw [integral_div, ← integral_prod G iG, integral_prod_symm G iG, div_le_iff₀ (by positivity)]
  apply (setIntegral_mono_on iG.integral_prod_right ic (measurableSet_box 0 r) bound).trans_eq
  rw [setIntegral_const, area_box 0 hr.le, smul_eq_mul, mul_comm]

end SquarePacking.WastedSpace.SharpWaste
