module

public import SquarePacking.WastedSpace.Transition.Marginal
public import SquarePacking.WastedSpace.Transition.Board
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed tile estimate with variable masks -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

variable {d r : ℝ} {a b : ℝ → ℝ}

private theorem near (q : UnitSquare) {p : Point} (hp : p ∈ q.closedTile) :
    |p.1 - q.center.1| ≤ 1 ∧ |p.2 - q.center.2| ≤ 1 := by
  let z := Complex.measurableEquivRealProd.symm p - Complex.measurableEquivRealProd.symm q.center
  have hz := q.closedTile_subset_disk hp
  change dist (Complex.measurableEquivRealProd.symm p)
    (Complex.measurableEquivRealProd.symm q.center) < 1 at hz
  rw [dist_eq_norm] at hz
  exact ⟨(Complex.abs_re_le_norm z).trans hz.le, (Complex.abs_im_le_norm z).trans hz.le⟩

private theorem product (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (q : UnitSquare) :
    IntegrableOn (fun z : Point => |signal r z.1| * |signal r z.2|) q.closedTile ∧
    (∫ z in q.closedTile, |signal r z.1| * |signal r z.2|) ≤ 16 * r ^ 2 := by
  let I (x : ℝ) := Icc (x - 1) (x + 1)
  have sub : q.closedTile ⊆ I q.center.1 ×ˢ I q.center.2 := by
    intro z hz
    obtain ⟨x,y⟩ := near q hz
    rw [abs_le] at x y
    exact ⟨⟨by linarith,by linarith⟩, ⟨by linarith,by linarith⟩⟩
  have cost (x : ℝ) : (∫ t in I x, |signal r t|) = 4 * r := by
    have first := (signal_period hr hu (x - 1)).2
    rw [sub_add_cancel] at first
    have hi : ∀ u v, u ≤ v → IntervalIntegrable (fun t => |signal r t|) volume u v :=
      fun u v h => (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr
        (integrable_signal r u v).abs
    have step := (signal_period hr hu x).2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at first step
    rw [show I x = Icc (x - 1) (x + 1) from rfl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi (x - 1) x (by linarith)) (hi x (x + 1) (by linarith)), first, step]
    ring
  have fi : IntegrableOn (fun z : Point => |signal r z.1| * |signal r z.2|)
      (I q.center.1 ×ˢ I q.center.2) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrable_signal r _ _).abs.mul_prod (integrable_signal r _ _).abs
  refine ⟨fi.mono_set sub, (setIntegral_mono_set fi (ae_of_all _ fun _ =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _)) (ae_of_all _ sub)).trans_eq ?_⟩
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun t => |signal r t|) (fun t => |signal r t|),
    cost, cost]
  ring

theorem test_integrable (ha : Mask d a) (hb : Mask d b) (hd : 0 ≤ d) (hu : r ≤ 1 / 2)
    (q : UnitSquare) : IntegrableOn (slitTest r a b) q.closedTile := by
  apply IntegrableOn.of_bound (by simp) (measurable_test ha hb hd r).1.aestronglyMeasurable 3
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs]
  exact (test_abs ha hb hu z).trans (by linarith only [signal_abs hu z.1, signal_abs hu z.2])

/-- The angle term is only paid where at least one mask is active at
the tile center. The remaining error sums using the global energy bound. -/
theorem variable_tile (ha : Mask d a) (hb : Mask d b) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (q : UnitSquare) :
    (∫ z in q.closedTile, slitTest r a b z) ≤
      (if 0 < a q.center.2 ∨ 0 < b q.center.1 then 8 * r * q.inclination ^ 2 else 0) +
      36 * d * (q.inclination ^ 2 + r ^ 2) := by
  let x := q.center.1
  let y := q.center.2
  let f := slitTest r (fun _ => a y) (fun _ => b x)
  have fixed : (∫ z in q.closedTile, f z) ≤
      (if 0 < a q.center.2 ∨ 0 < b q.center.1 then 8 * r * q.inclination ^ 2 else 0) := by
    split
    · exact frozen hr hu q (ha.range _) (hb.range _)
    · rename_i neg
      have u := le_antisymm (not_lt.mp (not_or.mp neg).1) (ha.range y).1
      have v := le_antisymm (not_lt.mp (not_or.mp neg).2) (hb.range x).1
      simp [f, slitTest, x, y, u, v]
  have ma : Mask d (fun _ => a y) :=
    ⟨fun _ => ha.range _, fun _ _ => by simp only [sub_self, abs_zero]; positivity⟩
  have mb : Mask d (fun _ => b x) :=
    ⟨fun _ => hb.range _, fun _ _ => by simp only [sub_self, abs_zero]; positivity⟩
  have fi : IntegrableOn f q.closedTile := test_integrable ma mb hd hu q
  have i := marginal_integrable ha hd hu y (S := q.closedTile) (by simp) measurable_id
  have j := marginal_integrable hb hd hu x (S := q.closedTile) (by simp) measurable_swap
  obtain ⟨m,p⟩ := product hr hu q
  have ij := fi.add i
  have ij' := ij.add j
  have comp := setIntegral_mono_on (test_integrable ha hb hd hu q)
    (ij'.add (m.const_mul (2 * d))) q.isClosed_closedTile.measurableSet
  have cost := comp (by
    intro z hz
    obtain ⟨u,v⟩ := near q hz
    have xerr := (hb.slope z.1 x).trans (mul_le_of_le_one_right hd u)
    have yerr := (ha.slope z.2 y).trans (mul_le_of_le_one_right hd v)
    have coeff : |a y * b x - a z.2 * b z.1| ≤ 2 * d := by
      rw [show a y * b x - a z.2 * b z.1 =
        -(a y * (b z.1 - b x) + (a z.2 - a y) * b z.1) by ring, abs_neg]
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (ha.range _).1, abs_of_nonneg (hb.range _).1]
      linarith only [(mul_le_of_le_one_left (abs_nonneg _) (ha.range y).2).trans xerr,
        (mul_le_of_le_one_right (abs_nonneg _) (hb.range z.1).2).trans yerr]
    have h := mul_le_mul_of_nonneg_right coeff (abs_nonneg (signal r z.1 * signal r z.2))
    rw [← abs_mul, abs_mul (signal r z.1)] at h
    simp only [Pi.add_apply, id_eq, marginalError, Prod.fst_swap, Prod.snd_swap, f, slitTest]
    linarith only [(le_abs_self _).trans h])
  simp only [Pi.add_apply, id_eq] at cost
  erw [integral_add ij' (m.const_mul (2 * d)), integral_add ij j, integral_add fi i,
    integral_const_mul] at cost
  simp only [id_eq, x, y] at cost
  linarith only [cost, fixed, (abs_le.mp (marginal ha hd hr hu q).1).2,
    (abs_le.mp (marginal hb hd hr hu q).2).2, mul_le_mul_of_nonneg_left p hd,
    mul_nonneg hd (sq_nonneg q.inclination)]

end SquarePacking.WastedSpace.Transition
