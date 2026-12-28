module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging the shoulders of a tapered envelope

On each chord add the two positive hinges that restore convexity.
A shoulder outside the chord can be assigned coefficient zero because
its hinge is affine there. Integrating reflected pairs gives the sharp
midpoint allowance (slope jump times length squared over eight).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Finite.Interpolation

private theorem hinge {x m : ℝ} (hx : x ≤ m) (z : ℝ) :
    max (x - z) 0 + max (2 * m - x - z) 0 ≤ 2 * max (m - z) 0 + (m - x) := by
  have h₁ := le_max_left (m - z) 0
  have h₂ := le_max_right (m - z) 0
  simp only [max_def] at *
  split_ifs at * <;> linarith

/-- The cost of each shoulder is at most one quarter of its downward
derivative jump on any chord of a unit square. -/
theorem chord_quadrature {g : ℝ → ℝ} {a b z w A B : ℝ}
    (hg : Continuous g) (hab : a ≤ b) (hlen : (b - a) ^ 2 ≤ 2)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : ConvexOn ℝ (Icc a b) (fun x => g x + A * max (x - z) 0 + B * max (x - w) 0)) :
    (b - a) * g ((a + b) / 2) ≤ (∫ x in a..b, g x) + (A + B) / 4 := by
  let m := (a + b) / 2
  have hm : 2 * m = a + b := by unfold m; ring
  have le : a ≤ m := by linarith
  have pair (x : ℝ) (hx : x ∈ Icc a m) :
      2 * g m - (A + B) * (m - x) ≤ g x + g (2 * m - x) := by
    have hx' : x ∈ Icc a b := ⟨hx.1, by linarith [hx.2]⟩
    have hy : 2 * m - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := hc.2 hx' hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul, show 1 / 2 * x + 1 / 2 * (2 * m - x) = m by ring] at h
    linarith only [h, mul_le_mul_of_nonneg_left (hinge hx.2 z) ha,
      mul_le_mul_of_nonneg_left (hinge hx.2 w) hb]
  have ic : IntervalIntegrable (fun _ => m) volume a m := intervalIntegrable_const
  have ix : IntervalIntegrable (fun x => x) volume a m := continuous_id.intervalIntegrable ..
  have ir : IntervalIntegrable (fun x => g (2 * m - x)) volume a m :=
    (hg.comp (continuous_const.sub continuous_id)).intervalIntegrable ..
  have ine := intervalIntegral.integral_mono_on le
    (intervalIntegrable_const.sub ((ic.sub ix).const_mul (A + B)))
    ((hg.intervalIntegrable ..).add ir) pair
  rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((ic.sub ix).const_mul (A + B)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ic ix, integral_id, intervalIntegral.integral_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      intervalIntegral.integral_add (hg.intervalIntegrable ..) ir,
      intervalIntegral.integral_comp_sub_left, show 2 * m - m = m by ring,
      show 2 * m - a = b by linarith, intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable ..) (hg.intervalIntegrable ..)] at ine
  unfold m at ine
  linarith only [ine, mul_le_mul_of_nonneg_left hlen (add_nonneg ha hb)]

end SquarePacking.Finite.Interpolation
