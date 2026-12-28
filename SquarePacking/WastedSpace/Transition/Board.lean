module

public import SquarePacking.WastedSpace.Transition.Masks
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed cancellation on the board and the complete lattice cells -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

variable {a b : ℝ → ℝ} {d r : ℝ}

theorem measurable_test (ha : Mask d a) (hb : Mask d b) (hd : 0 ≤ d) (r : ℝ) :
    Measurable (slitTest r a b) ∧ MeasurableSet (active r a b) := by
  have ma : Measurable (fun z : Point => a z.2) := (ha.cont hd).measurable.comp measurable_snd
  have mb : Measurable (fun z : Point => b z.1) := (hb.cont hd).measurable.comp measurable_fst
  have ms : Measurable (signal r) := measurable_const.sub (measurable_weight r)
  exact ⟨measurable_const.sub ((measurable_const.sub (ma.mul (ms.comp measurable_fst))).mul
    (measurable_const.sub (mb.mul (ms.comp measurable_snd)))),
    ((measurableSet_lt measurable_const ma).inter
      (measurableSet_lt (measurable_fract.comp measurable_fst) measurable_const)).union
      ((measurableSet_lt measurable_const mb).inter
        (measurableSet_lt (measurable_fract.comp measurable_snd) measurable_const))⟩

theorem test_abs (ha : Mask d a) (hb : Mask d b) (hu : r ≤ 1 / 2) (z : Point) :
    |slitTest r a b z| ≤ |signal r z.1| + 2 * |signal r z.2| := by
  have x : |a z.2 * signal r z.1| ≤ |signal r z.1| := by
    rw [abs_mul, abs_of_nonneg (ha.range _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha.range _).2
  have y : |b z.1 * signal r z.2| ≤ |signal r z.2| := by
    rw [abs_mul, abs_of_nonneg (hb.range _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb.range _).2
  have nx : |1 - a z.2 * signal r z.1| ≤ 2 :=
    (abs_sub ..).trans (by rw [abs_one]; linarith only [x, signal_abs hu z.1])
  rw [show slitTest r a b z = a z.2 * signal r z.1 +
    (1 - a z.2 * signal r z.1) * (b z.1 * signal r z.2) by unfold slitTest; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul (1 - _)]
  exact add_le_add x (mul_le_mul nx y (abs_nonneg _) (by norm_num))

/-- The only correction to the sum of the two one-dimensional charges is
a product of signed integrals. -/
theorem rectangle (ha : Mask d a) (hb : Mask d b) (hd : 0 ≤ d) (r x y X Y : ℝ) :
    (∫ z in Icc x X ×ˢ Icc y Y, slitTest r a b z) =
      (∫ t in Icc x X, signal r t) * (∫ t in Icc y Y, a t) +
      (∫ t in Icc x X, b t) * (∫ t in Icc y Y, signal r t) -
      (∫ t in Icc x X, signal r t * b t) * ∫ t in Icc y Y, signal r t * a t := by
  have eq : slitTest r a b = fun z => signal r z.1 * a z.2 + b z.1 * signal r z.2 -
      (signal r z.1 * b z.1) * (signal r z.2 * a z.2) := by
    ext z
    unfold slitTest
    ring
  have ix := integrable_signal r x X
  have iy := integrable_signal r y Y
  have ia := (ha.cont hd).integrableOn_Icc (μ := volume) (a := y) (b := Y)
  have ib := (hb.cont hd).integrableOn_Icc (μ := volume) (a := x) (b := X)
  have u := Integrable.mul_prod ix ia
  have v := Integrable.mul_prod ib iy
  have w := Integrable.mul_prod (ix.mul_continuousOn (hb.cont hd).continuousOn isCompact_Icc)
    (iy.mul_continuousOn (ha.cont hd).continuousOn isCompact_Icc)
  rw [eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
  erw [integral_sub (u.add v) w, integral_add u v, integral_prod_mul (signal r) a,
    integral_prod_mul b (signal r), integral_prod_mul (fun t => signal r t * b t)
      (fun t => signal r t * a t)]

theorem cell (ha : Mask d a) (hb : Mask d b) (hd : 0 ≤ d) (hr : 0 ≤ r) (hu : r ≤ 1 / 2)
    (x y : ℝ) :
    (∫ z in Icc x (x + 1) ×ˢ Icc y (y + 1), |slitTest r a b z|) ≤ 6 * r ∧
    |∫ z in Icc x (x + 1) ×ˢ Icc y (y + 1), slitTest r a b z| ≤ (2 * r * d) ^ 2 := by
  obtain ⟨sx,mx⟩ := signal_period hr hu x
  obtain ⟨sy,my⟩ := signal_period hr hu y
  constructor
  · have u := Integrable.mul_prod (integrable_signal r x (x + 1)).abs
      (integrableOn_const (C := (1 : ℝ)) (s := Icc y (y + 1)) (μ := volume)
        measure_Icc_lt_top.ne)
    have v := Integrable.mul_prod (integrableOn_const (C := (2 : ℝ)) (s := Icc x (x + 1))
      (μ := volume) measure_Icc_lt_top.ne) (integrable_signal r y (y + 1)).abs
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    apply (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (u.add v)
      (ae_of_all _ fun z => by simpa using test_abs ha hb hu z)).trans
    simp only [Pi.add_apply, integral_add u v, integral_prod_mul (fun t => |signal r t|)
      (fun _ => (1 : ℝ)), integral_prod_mul (fun _ => (2 : ℝ)) (fun t => |signal r t|),
      mx, my, setIntegral_const, measureReal_def, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    linarith
  rw [rectangle ha hb hd, sx, sy, zero_mul, mul_zero, add_zero, zero_sub, abs_neg, abs_mul, sq]
  exact mul_le_mul (hb.period hd hr hu x) (ha.period hd hr hu y) (abs_nonneg _) (by positivity)

theorem board (ha : Mask d a) (hb : Mask d b) (hd : 0 ≤ d) (hr : 0 ≤ r) (hu : r ≤ 1 / 2)
    (k : ℕ) :
    r * ((∫ t in Icc 0 (k + r), a t) + ∫ t in Icc 0 (k + r), b t) ≤
      (∫ z in rect (k + r) (k + r), slitTest r a b z) + ((k : ℝ) * (2 * r * d) + r) ^ 2 := by
  rw [rect, rectangle ha hb hd, signal_board k hr hu]
  have h := mul_le_mul (hb.board hd hr hu k) (ha.board hd hr hu k) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h
  linarith only [(le_abs_self _).trans h]

end SquarePacking.WastedSpace.Transition
