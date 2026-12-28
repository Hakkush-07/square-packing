module

public import SquarePacking.Covering.Arcs
public import SquarePacking.Covering.Sections
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-! # The phase shift of a tilted grid

The two projected chords leave a gap whose length is a third interval
intersection. Averaging the fractional-part primitive over a window of
width 1-c recovers precisely this gap, even for atoms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering

/-- For grid centers at a + ℤ use t = a + (c-s)/2. In this representative
of a period the only possibly nonzero chords come from two adjacent lines. -/
def periodLoad (c s t x : ℝ) :=
  let r := Int.fract (x - t)
  (tent c s (s - r) + tent c s (1 + s - r)) / (c * s)

/-- On the period beginning at t the two adjacent columns give this load. -/
theorem pair_of_chords {c s t x : ℝ} (hs : 0 < s) (hc : 0 < c)
    (q q' : UnitSquare) (cos₁ : Real.cos q.angle = c) (sin₁ : |Real.sin q.angle| = s)
    (cos₂ : Real.cos q'.angle = c) (sin₂ : |Real.sin q'.angle| = s)
    (align : t = q.center.1 + (c - s) / 2) (next : q'.center.1 = q.center.1 + 1)
    (hx : x ∈ Ico t (t + 1)) : periodLoad c s t x = chord q x + chord q' x := by
  have h := chord_eq_tent q (by norm_num : (0 : ℝ) < 1) hc hs cos₁ sin₁ x
  have h' := chord_eq_tent q' (by norm_num : (0 : ℝ) < 1) hc hs cos₂ sin₂ x
  simp only [one_mul] at h h'
  rw [show (c + s) / 2 - (x - q.center.1) = s - (x - t) by linarith] at h
  rw [show (c + s) / 2 - (x - q'.center.1) = 1 + s - (x - t) by linarith] at h'
  dsimp only [periodLoad]
  rw [Int.fract_eq_self.mpr (show x - t ∈ Ico 0 1 from
    ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩), ← h, ← h', ← mul_add]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem complement {s c r : ℝ} (hs : 0 ≤ s) (le : s ≤ c) (hc : c ≤ 1)
    (lo : 0 ≤ r) (hi : r ≤ 1) :
    tent c s (s - r) + tent c s (1 + s - r) + tent (1 - c) s r = s := by
  unfold tent
  grind

private def pulse (b t x : ℝ) := ∫ y in Ico 0 b, -Int.fract (t + y - x)

private theorem translate_fract (t x y : ℝ) :
    Int.fract (t + y - x) = Int.fract (y - Int.fract (x - t)) := by
  rw [show y - Int.fract (x - t) = t + y - x + ⌊x - t⌋ by
    linarith only [Int.fract_add_floor (x - t)], Int.fract_add_intCast]

private theorem wrap {y : ℝ} (lo : -1 ≤ y) (hi : y < 1) :
    Int.fract y = if y < 0 then y + 1 else y := by
  split
  · rw [← Int.fract_add_one y]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · exact Int.fract_eq_self.mpr ⟨by linarith, hi⟩

private theorem jump {s b : ℝ} (pos : 0 < s) (width : s + b ≤ 1)
    (t x : ℝ) {y : ℝ} (hy : y ∈ Ico 0 b) :
    -Int.fract (t + s + y - x) - -Int.fract (t + y - x) =
    (Ico (Int.fract (x - t) - s) (Int.fract (x - t))).indicator (fun _ => (1 : ℝ)) y - s := by
  obtain ⟨l, u⟩ := hy
  have a := Int.fract_nonneg (x - t)
  have z := Int.fract_lt_one (x - t)
  rw [add_assoc t s y, translate_fract t x (s + y), translate_fract t x y,
    wrap (y := s + y - Int.fract (x - t)) (by linarith) (by linarith),
    wrap (y := y - Int.fract (x - t)) (by linarith) (by linarith)]
  simp only [indicator, mem_Ico]
  split_ifs <;> grind

private theorem pulse_int {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) : Integrable (fun x => -Int.fract (f x)) μ :=
  (integrable_const (1 : ℝ)).mono' hf.fract.neg.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le)

private theorem pulse_diff {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (width : s + b ≤ 1)
    (t x : ℝ) : pulse b (t + s) x - pulse b t x = tent b s (Int.fract (x - t)) - b * s := by
  have int (a : ℝ) : Integrable (fun y => -Int.fract (a + y - x)) (volume.restrict (Ico 0 b)) :=
    pulse_int _ (f := fun y => a + y - x) (by fun_prop)
  rw [pulse, pulse, ← integral_sub (int _) (int _),
    setIntegral_congr_fun measurableSet_Ico (fun y hy => jump hs width t x hy),
    integral_sub ((integrable_const _).indicator measurableSet_Ico) (integrable_const _),
    integral_indicator_const _ measurableSet_Ico, integral_const, smul_eq_mul, smul_eq_mul,
    mul_one, measureReal_restrict_apply measurableSet_Ico,
    measureReal_restrict_apply MeasurableSet.univ, univ_inter, Ico_inter_Ico,
    Real.volume_real_Ico, Real.volume_real_Ico, sub_zero, max_eq_left hb.le, tent,
    max_comm (Int.fract (x - t) - s), min_comm (Int.fract (x - t)) b]

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

private theorem pulse_prod (b t : ℝ) :
    Integrable (Function.uncurry fun y x => -Int.fract (t + y - x))
      ((volume.restrict (Ico 0 b)).prod ν) :=
  pulse_int _ (f := fun p : ℝ × ℝ => t + p.1 - p.2) (by fun_prop)

private theorem pulse_mean {b : ℝ} (hb : 0 < b) (t : ℝ) :
    windowMean (primitive ν) b t = (∫ x, pulse b t x ∂ν) / b := by
  have eq := intervalIntegral.integral_comp_add_left (a := 0) (b := b) (primitive ν) t
  rw [add_zero, intervalIntegral.integral_of_le hb.le,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm)] at eq
  rw [windowMean, ← eq]
  exact congrArg (fun z : ℝ => z / b) (integral_integral_swap (pulse_prod ν b t))

theorem period_identity {c s : ℝ} (hs : 0 < s) (le : s ≤ c) (hc : c < 1) (t : ℝ) :
    (∫ x, periodLoad c s t x ∂ν) = ν.real univ - (1 - c) / (c * s) *
      (windowMean (primitive ν) (1 - c) (t + s) - windowMean (primitive ν) (1 - c) t) := by
  have hb := sub_pos.mpr hc
  have cp := hs.trans_le le
  have point (x : ℝ) : periodLoad c s t x =
      1 - (pulse (1 - c) (t + s) x - pulse (1 - c) t x) / (c * s) := by
    rw [pulse_diff hb hs (by linarith)]
    unfold periodLoad
    field_simp
    linarith only [complement hs.le le hc.le (Int.fract_nonneg (x - t))
      (Int.fract_lt_one _).le]
  have int (a : ℝ) : Integrable (pulse (1 - c) a) ν := (pulse_prod ν (1 - c) a).integral_prod_right
  simp_rw [point]
  have ok : Integrable (fun x => (pulse (1 - c) (t + s) x - pulse (1 - c) t x) / (c * s)) ν :=
    ((int (t + s)).sub (int t)).div_const _
  rw [integral_sub (integrable_const _) ok, integral_const,
    smul_eq_mul, mul_one, integral_div, integral_sub (int _) (int _),
    pulse_mean ν hb, pulse_mean ν hb]
  field_simp

/-- Input from integrating the two signs of the tilted tests against the cover. -/
def TiltedTest (ν : Measure ℝ) (E s : ℝ) : Prop :=
  ∀ t : ℝ, ν.real univ - E / 2 ≤ ∫ x, periodLoad (Real.sqrt (1 - s ^ 2)) s t x ∂ν

def TiltedTests (ν : Measure ℝ) (E : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → TiltedTest ν E s

theorem TiltedTest.step {ν : Measure ℝ} [IsFiniteMeasure ν] {E s : ℝ} (h : TiltedTest ν E s)
    (he : 0 ≤ E) (pos : 0 < s) (small : s ≤ 1 / 2) : WindowStep (primitive ν) E s := by
  let c := Real.sqrt (1 - s ^ 2)
  have nn : 0 ≤ c := Real.sqrt_nonneg _
  have eq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hi : c < 1 := by nlinarith
  have lo : s ≤ c := by nlinarith
  refine ⟨1 - c, by linarith, by nlinarith, ?_⟩
  intro t
  have bound := h t
  rw [period_identity ν pos lo hi] at bound
  have cp := pos.trans_le lo
  rw [← sub_le_iff_le_add']
  apply le_of_mul_le_mul_left _ (show 0 < (1 - c) / (c * s) by positivity)
  have lower : E / 2 ≤ (1 - c) / (c * s) * (E / s) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (show c * s ^ 2 ≤ 2 * (1 - c) by
      nlinarith [mul_le_of_le_one_left (sq_nonneg s) hi.le]) he]
  linarith only [bound, lower]

theorem TiltedTests.steps {ν : Measure ℝ} [IsFiniteMeasure ν] {E : ℝ} (h : TiltedTests ν E)
    (he : 0 ≤ E) : Steps ν E :=
  fun s pos small => (h s pos small).step he pos small

end SquarePacking.Covering
