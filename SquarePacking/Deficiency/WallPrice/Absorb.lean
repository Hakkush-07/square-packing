module

public import SquarePacking.Deficiency.WallPrice.Errors
public import SquarePacking.Deficiency.WallPrice.Limits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sum the finite residuals before passing to the wall

An error may depend on the strip, the height and the fixed cutoff.
The packing threshold may also depend on the interval index. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Filter
open scoped Topology

/-- Use the upper bound of one error per column and one more for
the last exterior edge. No rate uniform in the mesh is needed. -/
theorem absorb {α : Type} [Fintype α] (m : ℕ) {h R : ℕ → ℝ} (ph : ∀ i, 0 < h i)
    (pr : ∀ᶠ n in atTop, 0 < R n) {v cost : ℝ} {μ : ℕ → Measure ℝ}
    (err : α → ℕ × ℕ → ℝ≥0∞)
    (small : ∀ a, Tendsto (fun k : ℕ × ℕ =>
      err a k / ENNReal.ofReal (R k.2 * h k.1)) (atTop.curry atTop) (𝓝 0))
    (bound : ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      ENNReal.ofReal ((1 - h i) * cost) * ENNReal.ofReal (h i) ≤
        μ n (Icc (v - h i / 2) (v + h i / 2)) +
          (∑ a, ((m : ℝ≥0∞) + 1) * err a (i, n)) / ENNReal.ofReal (R n)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      ENNReal.ofReal ((1 - h i) * cost) * ENNReal.ofReal (h i) ≤
        μ n (Icc (v - h i / 2) (v + h i / 2)) + ENNReal.ofReal ε * ENNReal.ofReal (h i) := by
  intro ε pe
  have lim : Tendsto (fun k : ℕ × ℕ =>
      ∑ a, ((m : ℝ≥0∞) + 1) * (err a k / ENNReal.ofReal (R k.2 * h k.1)))
      (atTop.curry atTop) (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun a _ => ENNReal.Tendsto.const_mul (a := (m : ℝ≥0∞) + 1) (small a)
        (.inr (by finiteness)))
  have late := eventually_curry_iff.mp
    (ENNReal.tendsto_nhds_zero.mp lim _ (ENNReal.ofReal_pos.mpr pe))
  filter_upwards [bound, late] with i pay ready
  filter_upwards [pay, ready, pr] with n hn hn' pn
  apply hn.trans
  apply add_le_add le_rfl
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr pn).ne' ENNReal.ofReal_ne_top).mpr
  have p := mul_pos pn (ph i)
  have eq (a : α) := ENNReal.div_mul_cancel (b := err a (i, n))
    (ENNReal.ofReal_pos.mpr p).ne' ENNReal.ofReal_ne_top
  have scaled := mul_le_mul_left hn' (ENNReal.ofReal (R n * h i))
  rw [Finset.sum_mul] at scaled
  simp_rw [mul_assoc, eq] at scaled
  apply scaled.trans_eq
  rw [ENNReal.ofReal_mul pn.le]
  ac_rfl

end SquarePacking.Deficiency.WallPrice
