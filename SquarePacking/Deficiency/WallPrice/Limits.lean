module

public import SquarePacking.Deficiency.WallPrice.Fatou
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absorb the height margin and the local errors

The inner interval has relative length 1 − h. The common outer
interval has length h and contains every enlarged rectangle. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Filter Topology

theorem height_limit {μ : ℕ → Measure ℝ} {h : ℕ → ℝ} {r cost : ℝ}
    (pos : ∀ i, 0 < h i) (shrink : Tendsto h atTop (𝓝 0))
    (point : ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      ENNReal.ofReal ((1 - h i) * cost) * ENNReal.ofReal (h i) ≤
        μ n (Icc (r - h i / 2) (r + h i / 2)) + ENNReal.ofReal ε * ENNReal.ofReal (h i)) :
    ENNReal.ofReal cost ≤
      liminf (fun i => liminf (fun n => meanMass (μ n) (h i) r) atTop) atTop := by
  apply (le_liminf_iff).mpr
  intro a ha
  obtain ⟨b,ab,bc⟩ := exists_between ha
  have target : Tendsto (fun i => ENNReal.ofReal ((1 - h i) * cost))
      atTop (𝓝 (ENNReal.ofReal cost)) := by
    simpa using ENNReal.tendsto_ofReal ((shrink.const_sub 1).mul_const cost)
  obtain ⟨v,bv,vc⟩ := exists_between bc
  have room : Tendsto (fun i => b + ENNReal.ofReal (h i)) atTop (𝓝 b) := by
    simpa using (ENNReal.tendsto_ofReal shrink).const_add b
  obtain ⟨j,hj⟩ := (room.eventually (gt_mem_nhds bv)).exists
  filter_upwards [point _ (pos j),target.eventually (lt_mem_nhds vc)] with i cmp large
  apply lt_of_lt_of_le ab
  refine le_liminf_of_le (h := ?_)
  filter_upwards [cmp] with n use
  rw [meanMass]
  apply (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (pos i)).ne')
    (.inl ENNReal.ofReal_ne_top)).mpr
  apply (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top (show ENNReal.ofReal (h j) ≠ ∞ from ENNReal.ofReal_ne_top)
      (show ENNReal.ofReal (h i) ≠ ∞ from ENNReal.ofReal_ne_top))).mp
  rw [← add_mul]
  exact (mul_le_mul_left (hj.le.trans large.le) _).trans use

/-- The only local input is a finite inequality with an arbitrarily
small error per unit height. The first usable cutoff can depend on r. -/
theorem wall_limit (μ : ℕ → ℕ → Measure ℝ) [∀ j n, SFinite (μ j n)]
    (h : ℕ → ℝ) (pos : ∀ i, 0 < h i) (shrink : Tendsto h atTop (𝓝 0))
    (cost : ℝ → ℝ)
    (point : ∀ᵐ r, ∀ᶠ j in atTop, ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      ENNReal.ofReal ((1 - h i) * cost r) * ENNReal.ofReal (h i) ≤
        μ j n (Icc (r - h i / 2) (r + h i / 2)) + ENNReal.ofReal ε * ENNReal.ofReal (h i)) :
    (∫⁻ r, ENNReal.ofReal (cost r)) ≤
      liminf (fun j => liminf (fun n => μ j n univ) atTop) atTop := by
  apply local_to_wall μ h pos
  filter_upwards [point] with r hr
  filter_upwards [hr] with j hj
  exact height_limit pos shrink hj

end SquarePacking.Deficiency.WallPrice
