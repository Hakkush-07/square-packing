module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The normal displacement of two overlapping tiles

Take the middle half of the guaranteed transverse overlap. If
the normal spacing is too large, a rectangle over this interval
must meet a third tile. Separation from both faces rules it out.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y : ι → ℝ} {G : ι → Prop} {h ρ : ℝ} {i j : ι}

theorem Patch.pitch (P : Patch X Y G h) (hi : G i) (hj : G j) (pr : 0 < ρ) (sr : ρ ≤ 1)
    (small : 16 * h ≤ ρ) (xi : |X i| ≤ 2) (xj : |X j| ≤ 2)
    (yi : |Y i| ≤ 2) (yj : |Y j| ≤ 2) (overlap : |X j - X i| ≤ 1 - ρ)
    (lo : 0 < Y j - Y i) (up : Y j - Y i ≤ 3 / 2) :
    |Y j - Y i - 1| ≤ 4 * h / ρ := by
  have nh := P.nonneg
  have sep := (P.sep hi hj (by rintro rfl; linarith)).resolve_left
    (by linarith : ¬1 - 2 * h ≤ |X j - X i|)
  rw [abs_of_pos lo] at sep
  have tiny : 2 * h ≤ 2 * h / ρ := by
    rw [le_div_iff₀ pr]
    exact mul_le_of_le_one_right (by positivity) sr
  rw [show 4 * h / ρ = 2 * (2 * h / ρ) by ring]
  apply abs_le.mpr
  refine ⟨by linarith, ?_⟩
  by_contra! bad
  let m := (X i + X j) / 2
  have mid : |m| ≤ 2 := by
    unfold m
    exact abs_le.mpr ⟨by linarith [(abs_le.mp xi).1, (abs_le.mp xj).1],
      by linarith [(abs_le.mp xi).2, (abs_le.mp xj).2]⟩
  have gap : 2 * h / ρ < Y j - Y i - 1 - 2 * h := by linarith
  have size : h < (m + ρ / 4 - (m - ρ / 4)) * (Y j - 1 / 2 - h - (Y i + 1 / 2 + h)) := by
    linarith only [(div_lt_iff₀ pr).mp gap]
  obtain ⟨k, hk, x, y⟩ := P.fill (m - ρ / 4) (m + ρ / 4) (Y i + 1 / 2 + h)
    (Y j - 1 / 2 - h) (by linarith [(abs_le.mp mid).1]) (by linarith)
    (by linarith [(abs_le.mp mid).2]) (by linarith [(abs_le.mp yi).1]) (by linarith)
    (by linarith [(abs_le.mp yj).2]) size
  have a : 0 < Y k - Y i := by linarith only [y.1]
  have b : 0 < Y j - Y k := by linarith only [y.2]
  have midx : |X k - X i| < 1 - 2 * h := by
    unfold m at x
    apply abs_lt.mpr
    constructor <;> linarith only [x.1, x.2, small, pr, abs_le.mp overlap]
  have midy : |X j - X k| < 1 - 2 * h := by
    unfold m at x
    apply abs_lt.mpr
    constructor <;> linarith only [x.1, x.2, small, pr, abs_le.mp overlap]
  have s := (P.sep hi hk (by rintro rfl; linarith)).resolve_left midx.not_ge
  have t := (P.sep hk hj (by rintro rfl; linarith)).resolve_left midy.not_ge
  rw [abs_of_pos a] at s
  rw [abs_of_pos b] at t
  linarith only [s, t, up, sr, small]

end SquarePacking.WastedSpace.SharpWaste.Charging
