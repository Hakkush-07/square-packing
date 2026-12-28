module

public import SquarePacking.WastedSpace.BelowInteger.End
public import SquarePacking.WastedSpace.BelowInteger.StepCost
import Mathlib.Tactic.Linarith

/-! # A uniform allowance for the last block and the right margin

When the run first crosses S − 2R, the rounded last intercept is between
S − 2R − 1 and S − 2R + κU + pad. The roof over S bounds its height.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger.Block

open Staircase

/-- Scalar tests for room at the last cut and cost of the right margin.
Here u is the panel scale, U bounds the row count and D pays for the margin. -/
def marginTest (u χ z S R g₀ g U D : ℝ) : Prop :=
  let V := g - g₀ + 2 * κ z g
  let Y := height χ z S g
  0 < d z (g + V) ∧ 1 ≤ u ^ 2 * (g - V) ∧ u ^ 2 * (g + V) ≤ 2 ∧
    2 * u ^ 2 + κ z g * U + pad z g + g * Y ≤ 2 * R ∧
    wallCost u Y V (2 * R + 1 + V * Y) + z * (2 * R + 1) ^ 2 / 2 ≤ D

variable {u χ z S R g₀ g U D s t E : ℝ} {j M B P : ℕ}

private theorem margin_bounds (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g)
    (pχ : 0 ≤ χ) (ps : 0 ≤ S) (pg : g₀ ≤ g) (pu : 0 < u)
    (test : marginTest u χ z S R g₀ g U D)
    (lo : S - 2 * R - 1 ≤ t) (hi : t ≤ S - 2 * R + κ z g * U + pad z g)
    (py : 0 ≤ height χ z t g) :
    2 * u ^ 2 ≤ S - (t + g * height χ z t g) ∧
      rightCost u χ z S t g (g - g₀ + 2 * κ z g) ≤ D := by
  obtain ⟨_,_,_,space,fee⟩ := test
  have pt : 0 ≤ height χ z S g := div_nonneg (by positivity) hd.le
  have ts : t ≤ S := by
    linarith only [space,hi,mul_nonneg hg.le pt,sq_nonneg u]
  have y : height χ z t g ≤ height χ z S g :=
    div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left ts hz.le)) hd.le
  have room : 2 * u ^ 2 ≤ S - (t + g * height χ z t g) := by
    linarith only [hi,space,mul_le_mul_of_nonneg_left y hg.le]
  have gap : S - (t + g * height χ z t g) ≤ 2 * R + 1 := by
    linarith only [lo,mul_nonneg hg.le py]
  have pv := add_nonneg (sub_nonneg.mpr pg) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (bend_pos hz hg hd).le)
  refine ⟨room,le_trans ?_ fee⟩
  dsimp only [rightCost,wallCost]
  have w : S - t ≤ 2 * R + 1 := by linarith only [lo]
  have nn : 0 ≤ S - (t + g * height χ z t g) := (by positivity : 0 ≤ 2 * u ^ 2).trans room
  gcongr

/-- At a crossing we have enough room to use the clipped construction.
The full proposal can be larger than the available space. -/
theorem Run.stop_at (run : Run χ z R g₀ s g B E) (ready : Ready χ z s g j M B)
    (hz : 0 < z) (pχ : 0 ≤ χ) (ps : 0 ≤ S) (hg : 0 < g) (pg : g₀ ≤ g)
    (hd : 0 < d z g) (hn : 0 < d z (g + κ z g))
    (large : 2 ^ 34 ≤ u) (wide : 2 * u ^ 2 ≤ R) (cap : (M : ℝ) ≤ U)
    (test : marginTest u χ z S R g₀ g U D)
    (reach : (P : ℝ) + pad z g ≤ (M - (B : ℝ)) * Z z g)
    (before : s ≤ S - 2 * R) (past : S - 2 * R < advance s z g B P) :
    Fits univ (trapezoid χ z S) (area χ z S -
      (E + stepCost z g U + leftCost u χ z R g₀ + D)) := by
  let n := ⌊S - 2 * R - s⌋₊
  obtain ⟨short,lo,hi⟩ := final_width hz hg hd cap reach before past
  have py := (add_nonneg (Nat.cast_nonneg B) (div_nonneg (Nat.cast_nonneg n)
    (Z_pos hz hg hd).le)).trans (stop_height hz hg hd ready.roof short)
  have pu : 0 < u := by linarith
  obtain ⟨room,cost⟩ := margin_bounds hz hg hd pχ ps pg pu test lo hi py
  have fit := run.finish hz pχ hg hd ready.roof short large wide
    test.1 test.2.1 test.2.2.1 room
  exact fit.lower (by linarith only [cost,ready.last_cost hz hg hd hn cap short])

end SquarePacking.WastedSpace.BelowInteger.Block
