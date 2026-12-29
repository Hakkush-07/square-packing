module

public import SquarePacking.Deficiency.WallPrice.Projection
public import SquarePacking.Deficiency.WallPrice.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local prices inside one common height interval

Evaluate the two high-variation and area costs on their own
enlargements, then increase both to a single interval. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Spans Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ W μ : ℝ} {I : Finset ℤ}
    {q w : Point → ℝ≥0∞} {y t : ℝ}
    (Q : ↥I → Tube tile δ) (R : ↥I → Work)

/-- The density giving the three coefficients of normalize. -/
def account (W μ : ℝ) (q w : Point → ℝ≥0∞) (s h E : ℝ) :=
  density Q R W μ q w (2 / ENNReal.ofReal E)
    (ENNReal.ofReal (1 + 2 * s) * 2 / ENNReal.ofReal (h * E))
    (ENNReal.ofReal (104 * s) * 12 / ENNReal.ofReal E)

theorem account_exact (mq : Measurable q) (mw : Measurable w) (B : Set ℝ) (s h E : ℝ) :
    (∫⁻ z in B, account Q R W μ q w s h E y t z) =
      2 * (WallPeaks.high Q R W μ y t B / ENNReal.ofReal E) +
      ENNReal.ofReal (1 + 2 * s) *
        ((2 * ∫⁻ z in Icc y t ×ˢ B, q z) / ENNReal.ofReal (h * E)) +
      ENNReal.ofReal (104 * s) *
        ((12 * ∫⁻ z in Icc y t ×ˢ B, w z) / ENNReal.ofReal E) := by
  rw [account,rectangle Q R mq mw]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem enlarge (mq : Measurable q) (mw : Measurable w) {J M B : Set ℝ}
    (small : J ⊆ B) (low : M ⊆ B) (s h E : ℝ) :
    2 * (WallPeaks.high Q R W μ y t M / ENNReal.ofReal E) +
      ENNReal.ofReal (1 + 2 * s) *
        ((2 * ∫⁻ z in Icc y t ×ˢ J, q z) / ENNReal.ofReal (h * E)) +
      ENNReal.ofReal (104 * s) *
        ((12 * ∫⁻ z in Icc y t ×ˢ M, w z) / ENNReal.ofReal E) ≤
    ∫⁻ z in B, account Q R W μ q w s h E y t z := by
  rw [account_exact Q R mq mw]
  unfold WallPeaks.high
  simp only [div_eq_mul_inv]
  exact add_le_add (add_le_add
    (mul_le_mul_right (mul_le_mul_left (lintegral_mono_set low) _) _)
    (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right (lintegral_mono_set
      (prod_mono Subset.rfl small)) _) _) _))
    (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right (lintegral_mono_set
      (prod_mono Subset.rfl low)) _) _) _)

end SquarePacking.Deficiency.WallPrice
