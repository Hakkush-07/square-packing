module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The mass of a cap of a log-concave section profile -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.HypercubePacking.SectionProfile

/-- A probability density with second moment `1/12` must reach at least one
at its maximum. Test it against `(1/4-x²)₊` on the centered unit interval. -/
theorem one_le_peak {f : ℝ → ℝ} (hf : Integrable f) (h₂ : Integrable (fun x => x ^ 2 * f x))
    (hn : ∀ x, 0 ≤ f x) (hmax : ∀ x, f x ≤ f 0) (hm : ∫ x, f x = 1)
    (hv : ∫ x, x ^ 2 * f x = 1 / 12) : 1 ≤ f 0 := by
  let s := Icc (-(1/2 : ℝ)) (1/2)
  let w (x : ℝ) := 1/4-x^2
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hi : IntegrableOn w s := hw.continuousOn.integrableOn_compact isCompact_Icc
  have he : ∫ x in s, w x = 1/6 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    rw [show w = fun x : ℝ => 1/4 - x^2 from rfl,
      intervalIntegral.integral_sub (by exact continuous_const.intervalIntegrable ..)
        (by exact (continuous_id.pow 2).intervalIntegrable ..), intervalIntegral.integral_const,
      integral_pow]
    norm_num
  have hbound := integral_mono ((hf.const_mul (1/4)).sub h₂)
    ((integrable_indicator_iff (s := s) measurableSet_Icc).mpr (hi.const_mul (f 0)))
    (show ∀ x, (1/4:ℝ)*f x-x ^ 2 * f x ≤ s.indicator (fun y => f 0*w y) x by
      intro x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
        have hw' : 0 ≤ w x := by
          have h := sq_le_sq' hx.1 hx.2
          dsimp [w]; nlinarith
        have hh := mul_le_mul_of_nonneg_right (hmax x) hw'
        dsimp [w] at hh ⊢
        linarith only [hh]
      · rw [indicator_of_notMem hx]
        have hx' : 1/4 ≤ x ^ 2 := by
          change ¬ (-(1/2 : ℝ) ≤ x ∧ x ≤ 1/2) at hx
          rcases lt_or_ge x (-(1/2)) with hl | hl
          · nlinarith [sq_nonneg (x+1/2)]
          · have hh : 1/2 < x := lt_of_not_ge fun h => hx ⟨hl,h⟩
            nlinarith [sq_nonneg (x-1/2)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (hn x)])
  simp only [Pi.sub_apply] at hbound
  rw [integral_sub (hf.const_mul _) h₂, integral_const_mul, hm, hv,
    integral_indicator measurableSet_Icc,
    integral_const_mul, he] at hbound
  linarith

/-- For a log-concave, nonincreasing profile on the positive half-line the ratio
of two values a fixed distance apart decreases along the ray. -/
theorem shift_mul_le {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) (hm : AntitoneOn f (Ici 0))
    (hl : ConcaveOn ℝ {x | 0 ≤ x ∧ 0 < f x} (fun x => Real.log (f x)))
    {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) : f (s+v)*f 0 ≤ f s*f v := by
  by_cases hf : 0 < f (s+v)
  · have h₀ : 0 < f 0 := hf.trans_le (hm le_rfl (add_nonneg hs hv) (add_nonneg hs hv))
    have hs' : 0 < f s := hf.trans_le (hm hs (add_nonneg hs hv) (by linarith))
    have hv' : 0 < f v := hf.trans_le (hm hv (add_nonneg hs hv) (by linarith))
    rcases eq_or_lt_of_le (add_nonneg hs hv) with hz | hp
    · have h : s = 0 := by linarith
      simp [h, mul_comm]
    have step (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=s+v) :
        a/(s+v)*Real.log (f 0) + b/(s+v)*Real.log (f (s+v)) ≤ Real.log (f b) := by
      have h := hl.2 (x := 0) (y := s+v) ⟨le_rfl,h₀⟩ ⟨add_nonneg hs hv,hf⟩
        (div_nonneg ha hp.le) (div_nonneg hb hp.le) (by rw [← add_div,he,div_self hp.ne'])
      simpa only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ hp.ne'] using h
    apply (Real.log_le_log_iff (mul_pos hf h₀) (mul_pos hs' hv')).mp
    rw [Real.log_mul hf.ne' h₀.ne',Real.log_mul hs'.ne' hv'.ne']
    have he : s/(s+v) + v/(s+v) = 1 := by rw [← add_div,div_self hp.ne']
    linarith only [step s v hs hv rfl,step v s hv hs (add_comm ..),
      congrArg (· * Real.log (f 0)) he, congrArg (· * Real.log (f (s+v))) he]
  · rw [le_antisymm (le_of_not_gt hf) (hn _), zero_mul]
    exact mul_nonneg (hn _) (hn _)

/-- Integrating the shift inequality compensates a cap by half the section at its base. -/
theorem cap_compensation_of_shift {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (shift : ∀ {s v : ℝ}, 0 ≤ s → 0 ≤ v → f (s + v) * f 0 ≤ f s * f v)
    (hpeak : 1 ≤ f 0) (hhalf : ∫ v in Ici 0, f v = 1 / 2) {s : ℝ} (hs : 0 ≤ s) :
    ∫ v in Ici 0, f (s+v) ≤ f s / 2 := by
  have hi : Integrable (fun v => f (s+v)) :=
    ((measurePreserving_add_left volume s).integrable_comp hf.aestronglyMeasurable).mpr hf
  have h := setIntegral_mono_on (hi.integrableOn.mul_const (f 0)) (hf.integrableOn.const_mul (f s))
    measurableSet_Ici fun _ hv => shift hs hv
  rw [integral_mul_const,integral_const_mul,hhalf] at h
  have h₀ : 0 ≤ ∫ v in Ici 0, f (s+v) := integral_nonneg fun _ => hn _
  nlinarith only [h, mul_nonneg h₀ (sub_nonneg.mpr hpeak)]

/-- Cap compensation for a nonincreasing log-concave profile. -/
theorem cap_compensation {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hm : AntitoneOn f (Ici 0))
    (hl : ConcaveOn ℝ {x | 0 ≤ x ∧ 0 < f x} (fun x => Real.log (f x)))
    (hpeak : 1 ≤ f 0) (hhalf : ∫ v in Ici 0, f v = 1 / 2) {s : ℝ} (hs : 0 ≤ s) :
    ∫ v in Ici 0, f (s+v) ≤ f s / 2 :=
  cap_compensation_of_shift hf hn (fun hs hv => shift_mul_le hn hm hl hs hv) hpeak hhalf hs

end SquarePacking.HypercubePacking.SectionProfile
