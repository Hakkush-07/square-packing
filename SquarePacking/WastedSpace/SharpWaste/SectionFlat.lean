module

public import SquarePacking.WastedSpace.SharpWaste.SourceBudget
public import SquarePacking.WastedSpace.SharpWaste.EntryPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flatness on a physical subinterval

Pay for the common phase error only over the target interval,
which can be much shorter than the interval of starting labels.
The positive part left over is paid for by the path budget.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {s : ℝ}

theorem clipped_section (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    {D : ℝ → ℝ} (ii : Integrable D) (nn : ∀ y, 0 ≤ D y)
    {t a b u R H ε : ℝ} (hr : 0 ≤ R) (ph : 0 < H) (sh : H ≤ 1) (ne : 0 ≤ ε)
    (jac : ∀ y, |F.jacobian t y - 1| ≤ D y)
    (covers : Icc (u - R) (u + R) ⊆ F.position t '' Icc a b)
    {g : ℝ → ℝ} (mg : Measurable g) (cap : ∀ y, g y ∈ Icc 0 2)
    (good : ∀ y ∈ Icc a b, D y ≤ H → g (F.position t y) ≤ ε) :
    (∫ x in Icc (u - R) (u + R), g x) ≤
      4 / H * (∫ y in Icc a b, D y) + 2 * R * ε := by
  let h := fun x => max (g x - ε) 0
  have nh (x) : 0 ≤ h x := le_max_right ..
  have ch (x) : h x ≤ 2 := max_le (by linarith [(cap x).2]) (by norm_num)
  have it (f : ℝ → ℝ) (mf : Measurable f) (b : ∀ x, f x ∈ Icc 0 2) (p q : ℝ) :
      IntegrableOn f (Icc p q) := by
    apply (integrableOn_const (C := (2 : ℝ)) measure_Icc_lt_top.ne).mono' mf.aestronglyMeasurable
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (b x).1]; exact (b x).2
  have ih := it h ((mg.sub measurable_const).max measurable_const) (fun x => ⟨nh x, ch x⟩)
  have im : IntegrableOn h (F.position t '' Icc a b) := by rw [section_image]; exact ih _ _
  have cmp : (∫ x in F.position t '' Icc a b, h x) ≤ 4 / H * ∫ y in Icc a b, D y := by
    rw [← integral_const_mul]
    apply image_integral_loss F hv t measurableSet_Icc im (ii.integrableOn.const_mul _)
    intro y hy
    by_cases e : D y ≤ H
    · have z : h (F.position t y) = 0 := max_eq_right (sub_nonpos.mpr (good y hy e))
      rw [z, mul_zero]
      exact mul_nonneg (by positivity) (nn y)
    have big : 1 ≤ D y / H := (one_le_div ph).mpr (le_of_not_ge e)
    have cmp : D y ≤ D y / H := (le_div_iff₀ ph).mpr (mul_le_of_le_one_right (nn _) sh)
    have hj := (abs_le.mp (jac y)).2
    apply (mul_le_mul_of_nonneg_left (ch _) (F.jacobian_pos _ _).le).trans
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith
  have little := (setIntegral_mono_set im (ae_of_all _ nh)
    (Filter.Eventually.of_forall covers)).trans cmp
  have ci := integrableOn_const (C := ε)
    (measure_Icc_lt_top (a := u - R) (b := u + R) (μ := volume)).ne
  have l := integral_mono (it g mg cap (u - R) (u + R)) ((ih _ _).add ci)
    (fun x => show g x ≤ h x + ε by linarith [show g x - ε ≤ h x from le_max_left ..])
  simp only [Pi.add_apply] at l
  rw [integral_add (ih _ _) ci, setIntegral_const, length_side _ hr, smul_eq_mul] at l
  exact l.trans (add_le_add little le_rfl)

theorem chord_from_source {z : ℂ} {q Q ε : ℝ}
    (cost : ‖z * gridPhase q - 1‖ ≤ ε) :
    ‖z - gridPhase (-Q)‖ ≤ ε + 2 * Real.pi * |q - Q| := by
  have e := norm_sub_le_norm_sub_add_norm_sub z (gridPhase (-q)) (gridPhase (-Q))
  apply e.trans
  refine add_le_add ?_ ((norm_gridPhase_sub_le ..).trans_eq ?_)
  · rw [← mul_one ‖_‖, ← norm_gridPhase q, ← norm_mul, sub_mul, ← gridPhase_add, neg_add_cancel,
      gridPhase_zero]
    exact cost
  · rw [neg_sub_neg, abs_sub_comm]

end SquarePacking.WastedSpace.SharpWaste
