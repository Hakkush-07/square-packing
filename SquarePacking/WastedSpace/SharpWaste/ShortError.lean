module

public import SquarePacking.WastedSpace.SharpWaste.RowCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short affine fits anchored at the center character

Measure the excess over the phase drift allowed by a slope error κ.
The definition makes no choice of an intercept or reference tile.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def traceIntercept (V : Point → ℂ) (g : Point → ℝ) (p : Point) :=
  V p * gridPhase (-(p.1 * g p))

def shortError (V : Point → ℂ) (g : Point → ℝ) (r κ : ℝ) (p : Point) :=
  max ((∫ y in rowSpan p.1 r,
    sectionError (fun u => V (u, p.2)) (traceIntercept V g p) (g p) y) -
      2 * r * (2 * Real.pi * r * κ)) 0

theorem measurable_shortError {V : Point → ℂ} {g : Point → ℝ}
    (mv : Measurable V) (mg : Measurable g) (r κ : ℝ) :
    Measurable (shortError V g r κ) := by
  let f := fun p : Point × ℝ =>
    sectionError (fun u => V (u, p.1.2)) (traceIntercept V g p.1) (g p.1) p.2
  have mc : Measurable (traceIntercept V g) :=
    mv.mul (continuous_gridPhase.measurable.comp (measurable_fst.mul mg).neg)
  have mf : Measurable f := ((mv.comp (measurable_snd.prodMk
    (measurable_snd.comp measurable_fst))).sub ((mc.comp measurable_fst).mul
    (continuous_gridPhase.measurable.comp (measurable_snd.mul (mg.comp measurable_fst))))).norm
  have m : MeasurableSet {p : Point × ℝ | p.2 ∈ rowSpan p.1.1 r} :=
    (measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const)
      measurable_snd).inter (measurableSet_le measurable_snd
        ((measurable_fst.comp measurable_fst).add measurable_const))
  have e (p : Point) : (∫ y in rowSpan p.1 r, f (p, y)) =
      ∫ y, ({z : Point × ℝ | z.2 ∈ rowSpan z.1.1 r}.indicator f) (p, y) :=
    (integral_indicator (s := rowSpan p.1 r) (f := fun y => f (p, y)) measurableSet_Icc).symm
  change Measurable (fun p => max ((∫ y in rowSpan p.1 r, f (p, y)) -
    2 * r * (2 * Real.pi * r * κ)) 0)
  simp_rw [e]
  exact (((mf.indicator m).stronglyMeasurable.integral_prod_right'.measurable).sub
    measurable_const).max measurable_const

theorem shortError_bound {V : Point → ℂ} (mv : Measurable V) (nv : ∀ p, ‖V p‖ = 1)
    (g : Point → ℝ) {r κ : ℝ} (pr : 0 < r) (nk : 0 ≤ κ) (p : Point) :
    shortError V g r κ p ∈ Icc 0 (4 * r) := by
  have mc : ‖traceIntercept V g p‖ = 1 := by
    rw [traceIntercept, norm_mul, nv, norm_gridPhase, one_mul]
  have mh : Measurable (fun x => V (x, p.2)) :=
    mv.comp (measurable_id'.prodMk measurable_const)
  have h := integral_mono (integrableOn_sectionError mh (fun _ => nv _) mc (g p)
    (I := rowSpan p.1 r) measure_Icc_lt_top.ne)
    (integrableOn_const (C := (2 : ℝ)) measure_Icc_lt_top.ne)
    (sectionError_le (fun _ => nv _) mc (g p))
  rw [setIntegral_const, smul_eq_mul, show volume.real (rowSpan p.1 r) = _ from
    length_side p.1 pr.le] at h
  refine ⟨le_max_right .., max_le ?_ (by positivity)⟩
  exact (sub_le_self _ (by positivity)).trans (h.trans_eq (by ring))

theorem short_chord (V : Point → ℂ) (g : Point → ℝ) (nv : ∀ p, ‖V p‖ = 1)
    (c : ℂ) (s : ℝ) (p : Point) {y r κ : ℝ} (hy : y ∈ rowSpan p.1 r)
    (near : |g p - s| ≤ κ) :
    let H := fun u => V (u, p.2)
    sectionError H (traceIntercept V g p) (g p) y ≤
      sectionError H c s y + sectionError H c s p.1 + 2 * Real.pi * r * κ := by
  intro H
  have eq : sectionPhase (traceIntercept V g p) (g p) y =
      V p * gridPhase ((y - p.1) * g p) := by
    rw [sectionPhase, traceIntercept, mul_assoc, ← gridPhase_add]
    congr 2
    ring
  have cmp : sectionPhase c s y = sectionPhase c s p.1 * gridPhase ((y - p.1) * s) := by
    rw [sectionPhase, sectionPhase, mul_assoc, ← gridPhase_add]
    congr 2
    ring
  unfold sectionError
  rw [eq, add_assoc]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (sectionPhase c s y) _).trans
  apply add_le_add le_rfl
  apply (norm_sub_le_norm_sub_add_norm_sub _ (V p * gridPhase ((y - p.1) * s)) _).trans
  rw [cmp, ← sub_mul, norm_mul, norm_gridPhase, mul_one, ← mul_sub, norm_mul, nv, one_mul]
  apply add_le_add
  · rw [norm_sub_rev]
  apply (norm_gridPhase_sub_le ..).trans
  rw [← mul_sub, abs_mul, ← mul_assoc, abs_sub_comm s]
  have d : |y - p.1| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left d (by positivity)) near (abs_nonneg _)
    (mul_nonneg (by positivity) ((abs_nonneg _).trans d))

end SquarePacking.WastedSpace.SharpWaste
