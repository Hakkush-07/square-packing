module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Total positivity of interval convolution

For a translation kernel `f (x - u)`, integration over an interval preserves
nonnegativity of the ordered two-by-two determinants. This gives the ratio
inequality for cube sections directly, including at endpoints of the support.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.HypercubePacking.SectionProfile

/-- All ordered two-by-two minors of the translation kernel are nonnegative. -/
def OrderedMinors (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y u v : ℝ⦄, x ≤ y → u ≤ v → f (x - v) * f (y - u) ≤ f (x - u) * f (y - v)

theorem OrderedMinors.const_mul {f : ℝ → ℝ} (hf : OrderedMinors f) (c : ℝ) :
    OrderedMinors (fun t => c * f t) := by
  intro x y u v hxy huv
  simpa only [sq, mul_mul_mul_comm] using mul_le_mul_of_nonneg_left (hf hxy huv) (sq_nonneg c)

private def window (r x u : ℝ) : ℝ := if u ∈ Icc (x-r) (x+r) then 1 else 0

private theorem window_ordered (r : ℝ) {x y u v : ℝ} (hxy : x ≤ y) (huv : u ≤ v) :
    window r x v * window r y u ≤ window r x u * window r y v := by
  by_cases hxv : v ∈ Icc (x-r) (x+r)
  · by_cases hyu : u ∈ Icc (y-r) (y+r)
    · have hxu : u ∈ Icc (x-r) (x+r) := ⟨by linarith [hyu.1], huv.trans hxv.2⟩
      have hyv : v ∈ Icc (y-r) (y+r) := ⟨hyu.1.trans huv, by linarith [hxv.2]⟩
      simp [window, hxv, hyu, hxu, hyv]
    · simp only [window, ite_eq_right hyu, mul_zero]
      split_ifs <;> norm_num
  · simp only [window, ite_eq_right hxv, zero_mul]
    split_ifs <;> norm_num

theorem orderedMinors_interval (r : ℝ) :
    OrderedMinors (fun t : ℝ => if |t| ≤ r then 1 else 0) := by
  intro x y u v hxy huv
  have hw (z t : ℝ) : (if |z-t| ≤ r then (1:ℝ) else 0) = window r z t := by
    have he : |z-t| ≤ r ↔ t ∈ Icc (z-r) (z+r) := by
      rw [abs_le, mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    simp only [he, window]
  simpa only [hw] using window_ordered r hxy huv

private theorem integrated_minor {A B C D : ℝ → ℝ}
    (ha : Integrable A) (hb : Integrable B) (hc : Integrable C) (hd : Integrable D)
    (h : ∀ u v, B u * C v + C u * B v ≤ A u * D v + D u * A v) :
    (∫ u, B u) * (∫ u, C u) ≤ (∫ u, A u) * (∫ u, D u) := by
  have inner (u : ℝ) := integral_mono ((hc.const_mul (B u)).add (hb.const_mul (C u)))
    ((hd.const_mul (A u)).add (ha.const_mul (D u))) (h u)
  change ∀ u, (∫ v, B u * C v + C u * B v) ≤ ∫ v, A u * D v + D u * A v at inner
  simp_rw [integral_add (hc.const_mul _) (hb.const_mul _),
    integral_add (hd.const_mul _) (ha.const_mul _), integral_const_mul] at inner
  have outer := integral_mono ((hb.mul_const _).add (hc.mul_const _))
    ((ha.mul_const _).add (hd.mul_const _)) inner
  change (∫ u, B u * (∫ v, C v) + C u * (∫ v, B v)) ≤
    ∫ u, A u * (∫ v, D v) + D u * (∫ v, A v) at outer
  rw [integral_add (hb.mul_const _) (hc.mul_const _),
    integral_add (ha.mul_const _) (hd.mul_const _)] at outer
  simp only [integral_mul_const] at outer
  linarith only [outer]

/-- Taking moving integrals preserves the kernel inequality. The two signs of
each ordered minor agree even when the integration points occur in reverse order. -/
theorem OrderedMinors.movingIntegral {f : ℝ → ℝ} (hf : OrderedMinors f) (hm : Measurable f)
    (hb : ∀ t, |f t| ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    OrderedMinors (fun s => ∫ t in (s-r)..(s+r), f t) := by
  let F (x p : ℝ) := (Icc (x-r) (x+r)).indicator (fun t => f (t-p))
  have integrable (x p : ℝ) : Integrable (F x p) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    apply (integrableOn_const (C := (1:ℝ)) (hs := isCompact_Icc.measure_ne_top)).mono'
    · exact (hm.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    · exact ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hb (t-p)
  have formula (x p : ℝ) : ∫ t, F x p t = ∫ t in (x-p-r)..(x-p+r), f t := by
    rw [show F x p = _ from rfl, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_right]
    congr 1 <;> ring
  have val (x p t : ℝ) : F x p t = window r x t * f (t-p) := by
    by_cases ht : t ∈ Icc (x-r) (x+r) <;> simp [F, window, ht]
  intro x y p q hxy hpq
  have h := integrated_minor (integrable x p) (integrable x q) (integrable y p) (integrable y q)
    (fun u v => by
      have sign : 0 ≤ (window r x u*window r y v - window r x v*window r y u) *
          (f (u-p)*f (v-q) - f (u-q)*f (v-p)) := by
        rcases le_total u v with huv | hvu
        · exact mul_nonneg (sub_nonneg.mpr (window_ordered r hxy huv)) (sub_nonneg.mpr (hf huv hpq))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (window_ordered r hxy hvu))
            (sub_nonpos.mpr (by simpa [mul_comm] using hf hvu hpq))
      simp only [val]
      linarith only [sign])
  simpa only [formula] using h

/-- An even, nonnegative profile with ordered minors decreases on the positive ray. -/
theorem OrderedMinors.antitoneOn {f : ℝ → ℝ} (hf : OrderedMinors f)
    (hn : ∀ s, 0 ≤ f s) (he : ∀ s, f (-s) = f s) : AntitoneOn f (Ici 0) := by
  intro s hs t _ hst
  have h := hf (x := 0) (y := t+s) (show 0 ≤ t+s by linarith [show 0 ≤ s from hs]) hst
  simp only [zero_sub, he, add_sub_cancel_right, add_sub_cancel_left] at h
  exact (sq_le_sq₀ (hn t) (hn s)).mp (by simpa only [sq] using h)

theorem OrderedMinors.shift_mul_le {f : ℝ → ℝ} (hf : OrderedMinors f) {s v : ℝ}
    (hs : 0 ≤ s) (hv : 0 ≤ v) : f (s+v) * f 0 ≤ f s * f v := by
  have h := hf (x := 0) (y := v) (u := -s) (v := 0) hv (neg_nonpos.mpr hs)
  simpa [mul_comm, add_comm] using h

end SquarePacking.HypercubePacking.SectionProfile
