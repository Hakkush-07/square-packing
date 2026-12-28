module

public import SquarePacking.WastedSpace.SharpWaste.Spans.SpanGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for a phase wrap without changing the sample

If the gain exceeds one half in absolute value, twice its magnitude
pays for the whole target in units of the target cap. This avoids
having to select a measurable set of unwrapped heights.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

theorem wrap_cost {u v z C E R : ℝ} {right : Bool}
    (phase : 4 * integerDistance (directed right v - directed right u - directed right z) ≤ E)
    (nz : 0 ≤ z) (cap : z ≤ C) (small : C ≤ 1 / 4) (ne : 0 ≤ E) (se : E ≤ 1 / 2)
    (nonneg : 0 ≤ R) (rise : v - u ≤ R) :
    z ≤ R + E / 4 + 2 * C * |v - u| := by
  have nc := nz.trans cap
  rcases lt_or_ge (1 / 2) |v - u| with big|low
  · have bound := mul_le_mul_of_nonneg_left big.le nc
    linarith
  let d := directed right v - directed right u
  let b := directed right z
  have nd : |d| = |v - u| := by
    cases right
    · change |-v - -u| = _
      rw [neg_sub_neg,abs_sub_comm]
    rfl
  have nb : |b| = z := by cases right <;> simp [b,directed,abs_of_nonneg nz]
  have k : |d - b - round (d - b)| ≤ E / 4 := by
    change 4 * |d - b - round (d - b)| ≤ E at phase
    linarith
  have bound := unwrapped k (by rw [nd,nb]; linarith)
  have eq : |d - b| = |v - u - z| := by
    cases right
    · change |-v - -u - -z| = _
      rw [show -v - -u - -z = -(v - u - z) by ring,abs_neg]
    rfl
  rw [eq] at bound
  linarith only [rise,(abs_le.mp bound).1,
    mul_nonneg (show 0 ≤ 2 * C by positivity) (abs_nonneg (v-u))]

theorem secant_abs {x y H : ℝ} (hx : x ∈ Icc 0 H) (hy : y ∈ Icc 0 H)
    (small : H ≤ 1 / 2) :
    |(Real.cos y)⁻¹ - (Real.cos x)⁻¹| ≤ 2 * H * |y - x| := by
  have nn := hx.1.trans hx.2
  have coeff : (x+y)/2 + 2*H^3 ≤ 2 * H := by
    have sq : H ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [hx.2,hy.2,mul_le_mul_of_nonneg_left sq nn]
  have high := (sharp_secant hx hy small).trans (mul_le_mul_of_nonneg_right coeff
    (abs_nonneg _))
  have low := sharp_secant hy hx small
  rw [add_comm y x,abs_sub_comm x y] at low
  have neg := low.trans (mul_le_mul_of_nonneg_right coeff (abs_nonneg _))
  rw [abs_le]
  exact ⟨by linarith [(le_max_left _ _).trans neg],(le_max_left _ _).trans high⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
