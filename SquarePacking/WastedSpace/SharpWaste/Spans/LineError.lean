module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Distortion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Line integrals for nearby endpoints

Bound a segment by a centered interval independent of the second
endpoint. This avoids changing variables at a displaced bad point.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open scoped Interval

variable {w : Point → ℝ≥0∞} {D h : ℝ}

def lineError (w : Point → ℝ≥0∞) (D x t : ℝ) :=
  ∫⁻ z in Icc (x-D) (x+D), w (z,t)

theorem in_line {x y t : ℝ} (near : |y - x| ≤ D) :
    (∫⁻ z in uIcc x y, w (z,t)) ≤ lineError w D x t := by
  obtain ⟨a,b⟩ := abs_le.mp near
  exact lintegral_mono_set (uIcc_subset_Icc ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)

theorem line_measurable (mw : Measurable w) (D : ℝ) :
    Measurable (Function.uncurry (lineError w D)) := by
  let S := {p : Point × ℝ | p.2 ∈ Icc (p.1.1 - D) (p.1.1 + D)}
  have m : MeasurableSet S := (measurableSet_le
    ((measurable_fst.comp measurable_fst).sub_const D) measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_fst.comp measurable_fst).add_const D))
  have f : Measurable (fun a : Point × ℝ => w (a.2,a.1.2)) :=
    mw.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have k := (f.indicator m).lintegral_prod_right' (ν := volume)
  unfold Function.uncurry lineError
  simp_rw [← lintegral_indicator measurableSet_Icc]
  exact k

theorem line_integral (mw : Measurable w) (nd : 0 ≤ D) (t : ℝ) :
    (∫⁻ x, lineError w D x t) =
      ENNReal.ofReal (2*D) * ∫⁻ x, w (x,t) := by
  let b := fun x => w (x,t)
  have mb : Measurable b := mw.comp (measurable_id'.prodMk measurable_const)
  have eq : (fun x => lineError w D x t) = fun x => sweep volume b (2*D) (x + -D) := by
    ext x
    rw [sweep, uIcc_of_le (by linarith : x + -D ≤ x + -D + 2*D),
      show x + -D + 2*D = x + D by ring,← sub_eq_add_neg]
    rfl
  rw [eq,lintegral_add_right_eq_self,sweep_integral mb,abs_of_nonneg (by positivity)]

theorem line_total (mw : Measurable w) (nd : 0 ≤ D) (h : ℝ) :
    (∫⁻ t, ∫⁻ x, lineError w D x (t+h)) =
      ENNReal.ofReal (2*D) * ∫⁻ p, w p := by
  simp_rw [line_integral mw nd]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_right_eq_self (fun t => ∫⁻ x, w (x,t)) h,Measure.volume_eq_prod,
    lintegral_prod_symm _ mw.aemeasurable]

theorem line_total_swap (mw : Measurable w) (nd : 0 ≤ D) (h : ℝ) :
    (∫⁻ t, ∫⁻ x, lineError (w ∘ Prod.swap) D (t+h) x) =
      ENNReal.ofReal (2*D) * ∫⁻ p, w p := by
  have m := mw.comp measurable_swap
  have j : Measurable (Function.uncurry
      (fun t x => lineError (w ∘ Prod.swap) D (t+h) x)) :=
    (line_measurable m D).comp ((measurable_fst.add_const h).prodMk measurable_snd)
  rw [lintegral_lintegral_swap j.aemeasurable]
  have e (x) := lintegral_add_right_eq_self
    (fun t => lineError (w ∘ Prod.swap) D t x) h (μ := volume)
  simp_rw [e,line_integral m nd]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,Measure.volume_eq_prod,
    lintegral_prod _ mw.aemeasurable]
  rfl

end SquarePacking.WastedSpace.SharpWaste.Spans
