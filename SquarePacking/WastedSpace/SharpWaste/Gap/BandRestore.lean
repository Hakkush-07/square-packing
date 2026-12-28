module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BandScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The high neighborhood contributes a vanishing fraction of the waste -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

variable {x p a c C W M θ : ℝ}

def restoreFactor (C a c M : ℝ) := C * (8 * a / c) * (43 ^ 2 * π * M)

theorem restore_scaled (hx : 1 ≤ x) (pt : 0 < θ) (big : 1 / θ ≤ x)
    (pa : 0 < a) (pc : 0 < c) (height : c ≤ p * x ^ 6) (small : 2 * (2 * a / x ^ 12) ≤ p)
    (nc : 0 ≤ C) (nm : 0 ≤ M) (nw : 0 ≤ W) (waste : W ≤ M * x ^ 18) :
    let t := 2 * a / x ^ 12
    ENNReal.ofReal (C * (2 * t) / (p - t)) *
      (diskArea (bandRadius x + 10) * ENNReal.ofReal W) ≤
        ENNReal.ofReal (restoreFactor C a c M * θ * x ^ 18) := by
  intro t
  have px := zero_lt_one.trans_le hx
  have pos : 0 < t := by unfold t; positivity
  change 2 * t ≤ p at small
  have gap : 0 < p - t := by linarith
  have rate : C * (2 * t) / (p - t) ≤ C * (8 * a / c) / x ^ 6 := by
    have h : c ≤ 2 * (p - t) * x ^ 6 := height.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have le : 2 * t / (p - t) ≤ 8 * a / c / x ^ 6 := by
      rw [div_div,div_le_div_iff₀ gap (by positivity)]
      have eq : 2 * t * (c * x ^ 6) = 4 * a * c / x ^ 6 := by unfold t; field_simp; ring
      rw [eq,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h pa.le]
    rw [mul_div_assoc C,mul_div_assoc C (8 * a / c)]
    exact mul_le_mul_of_nonneg_left le nc
  have nb : 0 ≤ bandRadius x + 10 := by unfold bandRadius; positivity
  have radius : bandRadius x + 10 ≤ 43 * x ^ 2 := by
    unfold bandRadius
    linarith [one_le_pow₀ (n := 2) hx]
  have disk : diskArea (bandRadius x + 10) =
      ENNReal.ofReal ((bandRadius x + 10) ^ 2 * π) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow nb,diskArea]
    have eq : ENNReal.ofReal π = (NNReal.pi : ℝ≥0∞) :=
      @ENNReal.ofReal_coe_nnreal NNReal.pi
    rw [eq]
  rw [disk,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  trans C * (8 * a / c) / x ^ 6 * ((43 * x ^ 2) ^ 2 * π * (M * x ^ 18))
  · gcongr
  have fine : 1 / x ^ 2 ≤ θ := (div_le_iff₀ (by positivity)).mpr
    ((div_le_iff₀' pt).mp (big.trans (le_self_pow₀ hx (by decide : 2 ≠ 0))))
  unfold restoreFactor
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fine
    (show 0 ≤ C * (8 * a / c) * (43 ^ 2 * π * M) by positivity)) (by positivity))
  exact le_of_eq (by field_simp)

end SquarePacking.WastedSpace.SharpWaste.Gap
