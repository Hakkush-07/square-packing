module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnPrice
import Mathlib.Tactic.Linarith

/-! # From a straight starting section to an orthogonal terminal leaf -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {v u : Point → ℝ} {s t₀ a b l r : ℝ}

/-- Integrate a uniform path bound once, including labels that fail the
minimum Jacobian test. The physical end may be a subset of a leaf. -/
theorem return_window (F : TransverseFlow v s) (G : TransverseFlow u t₀)
    (hv : ContDiff ℝ 1 v) (perp : ∀ p, v p.swap = -u p) (anchor : s ∈ Icc l r)
    {c : ℝ} {E : Set ℝ} (me : MeasurableSet E)
    (time : ∀ x ∈ E, G.position x c ∈ Icc l r)
    (labels : ∀ x ∈ E, crossingLabel G F c x ∈ Icc a b)
    {f : Point → ℝ} (mf : Measurable f) (nn : ∀ p, 0 ≤ f p) (cap : ∀ p, f p ≤ 2)
    {J : ℝ → ℝ≥0∞} (mj : Measurable J) {B : ℝ} (nb : 0 ≤ B)
    (cost : (∫⁻ y, J y) ≤ ENNReal.ofReal B)
    (low : ∀ y ∈ stableLabels F a b l r, ∀ t ∈ Icc l r,
      ENNReal.ofReal (f (F.sectionPath y t)) ≤ ENNReal.ofReal (f (F.sectionPath y s)) + J y) :
    (∫ x in E, f (x,G.position x c)) ≤
      (∫ y in Icc a b, f (y,s)) + B + 6 * windowCost F a b l r v := by
  let g := fun y => f (y,s)
  have mg : Measurable g := mf.comp (measurable_id'.prodMk measurable_const)
  have ig : IntegrableOn g (Icc a b) := by
    apply (integrableOn_const (C := (2 : ℝ)) measure_Icc_lt_top.ne).mono'
      mg.aestronglyMeasurable
    exact ae_of_all _ fun y => (Real.norm_of_nonneg (nn (y,s))).trans_le (cap _)
  let D := fun y => ENNReal.ofReal (g y) + J y
  have md : Measurable D := mg.ennreal_ofReal.add mj
  let R := fun x => f (x,G.position x c)
  have step (x) (hx : x ∈ E) (stable : crossingLabel G F c x ∈ stableLabels F a b l r) :
      ENNReal.ofReal (R x) ≤ D (crossingLabel G F c x) := by
    have h := low _ stable _ (time x hx)
    have eq : F.position (G.position x c) (crossingLabel G F c x) = x :=
      F.position_label (x,G.position x c)
    simp only [TransverseFlow.sectionPath,eq,F.initial] at h
    exact h
  have flux := return_flux F G hv perp anchor me time labels (fun _ => nn _) (fun _ => cap _)
    md step
  have ni : 0 ≤ ∫ y in Icc a b, g y := integral_nonneg fun _ => nn _
  have nw : 0 ≤ windowCost F a b l r v :=
    integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg ni nb)
    (mul_nonneg (by norm_num) nw))).mp
  by_cases ir : IntegrableOn R E
  · rw [ofReal_integral_eq_lintegral_ofReal ir (ae_of_all _ fun _ => nn _),
      ENNReal.ofReal_add (add_nonneg ni nb) (mul_nonneg (by norm_num) nw),
      ENNReal.ofReal_add ni nb,ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ fun _ => nn _)]
    unfold D at flux
    rw [lintegral_add_right _ mj] at flux
    exact flux.trans (add_le_add (add_le_add le_rfl
      ((setLIntegral_le_lintegral _ _).trans cost)) le_rfl)
  rw [integral_undef ir,ENNReal.ofReal_zero]
  exact bot_le

end SquarePacking.WastedSpace.SharpWaste.Gap
