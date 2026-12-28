module

public import SquarePacking.WastedSpace.SharpWaste.RestartPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Window cost from a density on physical space

A bound on the transverse derivative by C times the density supplies
the required distortion estimate whenever C times the reset budget
is at most a quarter of the nominal width.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

namespace Restart

variable {v w : Point → ℝ} {t₀ : ℝ} (F : TransverseFlow v t₀)

def swept (w : Point → ℝ) (a b s t : ℝ) : ℝ :=
  ∫ u in s..t, ∫ y in Icc (F.position u a) (F.position u b), w (y, u)

theorem swept_total (hw : Continuous w) (iw : Integrable w) (nw : ∀ p, 0 ≤ w p)
    {a b s t : ℝ} (ab : a ≤ b) (st : s ≤ t) :
    swept F w a b s t ≤ ∫ p, w p := by
  rw [swept, intervalIntegral.integral_of_le st, ← integral_Icc_eq_integral_Ioc]
  rw [Measure.volume_eq_prod] at iw ⊢
  rw [integral_prod_symm w iw]
  have cmp : ∀ᵐ u : ℝ ∂volume, (∫ y in Icc (F.position u a) (F.position u b), w (y, u)) ≤
      ∫ y, w (y, u) := by
    filter_upwards [iw.prod_left_ae] with u hu
    exact setIntegral_le_integral hu (ae_of_all _ fun _ => nw _)
  exact (integral_mono_ae (continuous_swept F hw ab).integrableOn_Icc
    iw.integral_prod_right.integrableOn (ae_restrict_of_ae cmp)).trans
      (setIntegral_le_integral iw.integral_prod_right (ae_of_all _ fun _ =>
        integral_nonneg fun _ => nw _))

theorem swept_distortion (hv : ContDiff ℝ 1 v)
    (hw : Continuous w) {C : ℝ} (grad : ∀ p, |transverseDerivative v p| ≤ C * w p)
    {a b s t : ℝ} (ab : a ≤ b) (st : s ≤ t) :
    |(F.position t b - F.position t a) - (F.position s b - F.position s a)| ≤
      C * swept F w a b s t := by
  let d := fun u => v (F.position u b, u) - v (F.position u a, u)
  have cd : Continuous d := (hv.continuous.comp ((F.continuous_trajectory b).prodMk
    continuous_id')).sub (hv.continuous.comp ((F.continuous_trajectory a).prodMk continuous_id'))
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ =>
    (F.velocity u b).sub (F.velocity u a)) (cd.intervalIntegrable (μ := volume) s t)
  simp only [Pi.sub_apply] at eq
  rw [← eq, ← Real.norm_eq_abs, swept, intervalIntegral.integral_of_le st,
    intervalIntegral.integral_of_le st, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono cd.norm.integrableOn_Icc
    ((continuous_swept F hw ab).integrableOn_Icc.const_mul C)
  intro u
  let I := Icc (F.position u a) (F.position u b)
  have order := (F.strictMono_position u).monotone ab
  change ‖d u‖ ≤ C * ∫ y in I, w (y, u)
  rw [Real.norm_eq_abs, ← integral_const_mul]
  apply (section_variation hv u (right_mem_Icc.mpr order)).trans
  have ct : Continuous (fun y => |transverseDerivative v (y, u)|) :=
    ((continuous_transverseDerivative hv).comp (continuous_id'.prodMk continuous_const)).abs
  have cw : Continuous (fun y => w (y, u)) := hw.comp (continuous_id'.prodMk continuous_const)
  exact integral_mono ct.integrableOn_Icc (cw.integrableOn_Icc.const_mul C) fun _ => grad _

/-- The reset system for any differentiable velocity and continuous charge density. -/
def flowSystem (hv : ContDiff ℝ 1 v) (hw : Continuous w) (nw : ∀ p, 0 ≤ w p)
    {C U B : ℝ} (hc : 0 ≤ C) (grad : ∀ p, |transverseDerivative v p| ≤ C * w p)
    (up : 0 < U) (bp : 0 < B) (small : C * B ≤ U / 4) (finish : ℝ) : System where
  wall := F.sectionEquiv
  cost := swept F w
  U := U
  B := B
  finish := finish
  up := up
  bp := bp
  nn _ st := intervalIntegral.integral_nonneg_of_forall st (fun _ => integral_nonneg fun _ => nw _)
  time ab _ _ := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_swept F hw ab).intervalIntegrable ..)
    ((continuous_swept F hw ab).intervalIntegrable ..)
  space := by
    intro a b c s t ab bc _
    unfold swept
    rw [← intervalIntegral.integral_add ((continuous_swept F hw ab).intervalIntegrable ..)
      ((continuous_swept F hw bc).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro u _
    have m := (F.strictMono_position u).monotone
    have cw : Continuous (fun y => w (y, u)) := hw.comp (continuous_id'.prodMk continuous_const)
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (m ab),
      ← intervalIntegral.integral_of_le (m bc), ← intervalIntegral.integral_of_le (m (ab.trans bc))]
    exact intervalIntegral.integral_add_adjacent_intervals
      (cw.intervalIntegrable ..) (cw.intervalIntegrable ..)
  cont := by
    intro a b ab s
    unfold swept
    exact intervalIntegral.continuous_primitive (fun _ _ =>
      (continuous_swept F hw ab).intervalIntegrable ..) s
  distortion ab st cost := (swept_distortion F hv hw grad ab st).trans
    ((mul_le_mul_of_nonneg_left cost hc).trans small)

end Restart

end SquarePacking.WastedSpace.SharpWaste
