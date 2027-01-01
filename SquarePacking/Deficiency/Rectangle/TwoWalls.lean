module

public import SquarePacking.Deficiency.Rectangle.Scales
public import SquarePacking.Deficiency.Wall
public import SquarePacking.Deficiency.WallPrice.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two horizontal walls share the four-wall budget

Take limits for all four walls at once. Of the bottom and top, at least
one has cost at most two. Only that wall needs to satisfy the cap tests.
This argument uses no information about the width of the board.
-/

public section

open Filter Topology
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

theorem critical_eq_twice_kappa : Wall.critical = 2 * kappa := by
  rw [Wall.critical, kappa]
  ring

private theorem horizontal_wall (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i ≤ 4) : ∃ i, (i = 0 ∨ i = 1) ∧ w i ≤ 2 := by
  have pair : ∑ i ∈ ({0, 1} : Finset (Fin 4)), w i ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw i)).trans total
  simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] at pair
  rcases le_total (w 0) 2 with low | high
  · exact ⟨0, Or.inl rfl, low⟩
  · exact ⟨1, Or.inr rfl, by linarith only [pair, high]⟩

/-- The cap estimates can be proved after the subsequence and the wall
have been fixed. The same low and middle costs must work at every cutoff. -/
theorem two_wall_coefficient {c : ℝ} (pc : 0 < c)
    (L B : ℕ → Fin 4 → ℝ≥0∞) (H : ℕ → ℕ → Fin 4 → ℝ≥0∞)
    (area : ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∑ s, (2 * L n s + 2 * B n s + H j n s) ≤ ENNReal.ofReal (4 + ε))
    (tests : ∀ (pick : ℕ → ℕ) (i : Fin 4) (l b : ℝ≥0∞) (h : ℕ → ℝ≥0∞),
      StrictMono pick → (i = 0 ∨ i = 1) →
      Tendsto (fun n => L (pick n) i) atTop (𝓝 l) →
      Tendsto (fun n => B (pick n) i) atTop (𝓝 b) →
      (∀ j, Tendsto (fun n => H j (pick n) i) atTop (𝓝 (h j))) →
      (∀ j, ∀ᶠ n in atTop, H j (pick n) i ≤ 5) →
      l ≠ ∞ → b ≠ ∞ → liminf h atTop ≠ ∞ →
      Wall.Tests l.toReal b.toReal (liminf h atTop).toReal (c ^ (-(8 / 3 : ℝ)))) :
    kappa ≤ c := by
  obtain ⟨pick, l, b, h, inc, low, mid, high, costs, total⟩ := WallPrice.common_limits L B H area
  obtain ⟨fin, budget⟩ := WallPrice.real_budget (h := fun i => liminf (fun j => h j i) atTop) total
  obtain ⟨i, side, cheap⟩ := horizontal_wall _ (fun _ => by positivity) budget
  obtain ⟨fl, fb, fh⟩ := fin i
  have test := tests pick i (l i) (b i) (fun j => h j i) inc side (low i) (mid i)
    (fun j => high j i) (fun j => WallPrice.high_eventually_le (costs j) (high j i)) fl fb fh
  have bound := test.critical_le_mul pc (by norm_num : (0 : ℝ) < 2)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg cheap
  rw [critical_eq_twice_kappa] at bound
  linarith only [bound]

end SquarePacking.Deficiency.Rectangle
