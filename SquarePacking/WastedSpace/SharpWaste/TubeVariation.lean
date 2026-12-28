module

public import SquarePacking.WastedSpace.SharpWaste.SectionTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport between either endpoint and an anchor

Integrate the transverse derivative over the swept physical interval.
Its integral controls both the difference of two accumulated sources
and the change in distance between a label and the left wall.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {t₀ : ℝ}

/-- Total transverse variation on a tube between two sections. -/
def tubeVariation (F : TransverseFlow v t₀) (x z t : ℝ) (f : Point → ℝ) : ℝ :=
  ∫ u in uIcc t₀ t, ∫ y in Icc (F.position u x) (F.position u z),
    |transverseDerivative f (y, u)|

/-- Signed source integral from the anchor. -/
def sourceIntegral (F : TransverseFlow v t₀) (t : ℝ) (f : Point → ℝ) (y : ℝ) : ℝ :=
  ∫ u in t₀..t, f (F.position u y, u)

theorem section_variation {f : Point → ℝ} (hf : ContDiff ℝ 1 f)
    (t : ℝ) {x y z : ℝ} (hy : y ∈ Icc x z) :
    |f (y, t) - f (x, t)| ≤ ∫ u in Icc x z, |transverseDerivative f (u, t)| := by
  have der (r : ℝ) : HasDerivAt (fun u => f (u, t)) (transverseDerivative f (r, t)) r :=
    (hf.differentiable one_ne_zero (r, t)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))
  have hc : Continuous (fun u => transverseDerivative f (u, t)) :=
    (continuous_transverseDerivative hf).comp (continuous_id'.prodMk continuous_const)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
    (hc.intervalIntegrable (μ := volume) x y)
  rw [← eq, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  rw [uIoc_of_le hy.1]
  simp_rw [Real.norm_eq_abs]
  exact setIntegral_mono_set hc.abs.integrableOn_Icc (ae_of_all _ fun _ => abs_nonneg _)
    (Filter.Eventually.of_forall fun p hp => ⟨hp.1.le, hp.2.trans hy.2⟩)

theorem continuous_swept (F : TransverseFlow v t₀)
    {f : Point → ℝ} (hf : Continuous f) {x z : ℝ} (hx : x ≤ z) :
    Continuous (fun u => ∫ y in Icc (F.position u x) (F.position u z),
      f (y, u)) := by
  have eq (u : ℝ) :
      (∫ y in Icc (F.position u x) (F.position u z), f (y, u)) =
      ∫ y in F.position u x..F.position u z, f (y, u) := by
    rw [intervalIntegral.integral_of_le ((F.strictMono_position u).monotone hx),
      integral_Icc_eq_integral_Ioc]
  simp_rw [eq]
  have prim (l : ℝ) : Continuous (fun u =>
      ∫ y in (0 : ℝ)..F.position u l, f (y, u)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun u y => f (y, u))
      (hf.comp continuous_swap) (F.continuous_trajectory l)
  refine ((prim z).sub (prim x)).congr fun u => ?_
  have hc : Continuous (fun y => f (y, u)) :=
    hf.comp (continuous_id'.prodMk continuous_const)
  exact intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)

theorem continuous_section_variation (F : TransverseFlow v t₀)
    {f : Point → ℝ} (hf : ContDiff ℝ 1 f) {x z : ℝ} (hx : x ≤ z) :
    Continuous (fun u => ∫ y in Icc (F.position u x) (F.position u z),
      |transverseDerivative f (y, u)|) :=
  continuous_swept F (continuous_transverseDerivative hf).abs hx

theorem source_variation (F : TransverseFlow v t₀) (t : ℝ)
    {f : Point → ℝ} (hf : ContDiff ℝ 1 f) {x y z : ℝ} (hy : y ∈ Icc x z) :
    |sourceIntegral F t f y - sourceIntegral F t f x| ≤ tubeVariation F x z t f := by
  have hc (l) : Continuous (fun u => f (F.position u l, u)) :=
    hf.continuous.comp ((F.continuous_trajectory l).prodMk continuous_id')
  rw [sourceIntegral, sourceIntegral, ← intervalIntegral.integral_sub
    ((hc y).intervalIntegrable ..) ((hc x).intervalIntegrable ..), ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  simp_rw [Real.norm_eq_abs]
  rw [uIoc, ← integral_Icc_eq_integral_Ioc]
  have ic := continuous_section_variation F hf (hy.1.trans hy.2)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ic.integrableOn_Icc
  exact ae_of_all _ fun u => section_variation hf u
    ⟨(F.strictMono_position u).monotone hy.1, (F.strictMono_position u).monotone hy.2⟩

theorem position_variation (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v) (t : ℝ)
    {x y z : ℝ} (hy : y ∈ Icc x z) :
    |F.position t y - y - (F.position t x - x)| ≤ tubeVariation F x z t v := by
  have eq (l : ℝ) : sourceIntegral F t v l = F.position t l - l := by
    have hc : Continuous (fun u => v (F.position u l, u)) :=
      hv.continuous.comp ((F.continuous_trajectory l).prodMk continuous_id')
    simpa only [sourceIntegral, F.initial] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => F.velocity u l) (hc.intervalIntegrable (μ := volume) t₀ t)
  rw [← eq, ← eq]
  exact source_variation F t hv hy

/-- The common drift cancels regardless of the lifetime. -/
theorem relative_drift (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    {f : Point → ℝ} (hf : ContDiff ℝ 1 f) (s t : ℝ) {x y z : ℝ} (hy : y ∈ Icc x z) :
    let q := sourceIntegral F t f
    |q y - q x + s * (F.position t y - y - (F.position t x - x))| ≤
      tubeVariation F x z t f + |s| * tubeVariation F x z t v := by
  intro q
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact add_le_add (source_variation F t hf hy) (mul_le_mul_of_nonneg_left
    (position_variation F hv t hy) (abs_nonneg s))

end SquarePacking.WastedSpace.SharpWaste
