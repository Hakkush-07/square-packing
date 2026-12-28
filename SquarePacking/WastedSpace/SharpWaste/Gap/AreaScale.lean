module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LongAgreement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical area of the long and restarted exceptional sets
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans

/-- The coverage loss in the restarted estimate costs x³⁴ in area.
Its x⁻⁶ weight is essential before dividing by the high threshold.
Take B or k equal to zero for the long estimate. The constants may
depend on a fixed choice of the stage parameters. -/
theorem exceptional_scale {C B k V M ε : ℝ}
    (nc : 0 ≤ C) (nb : 0 ≤ B) (nk : 0 ≤ k) (nv : 0 ≤ V) (nm : 0 ≤ M) (pe : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (A : ℝ≥0∞) (w b : ℝ), 0 ≤ w → w ≤ M * x ^ 18 → 1 / x ^ 7 ≤ b →
      ENNReal.ofReal (b / 4) * A ≤
        highPrice x C B k w + ENNReal.ofReal (V * ((diskArea 200).toReal * w)) →
      A ≤ ENNReal.ofReal (ε * x ^ 36) := by
  let D := (diskArea 200).toReal
  have nd : 0 ≤ D := ENNReal.toReal_nonneg
  let H := 9 * C * (D * M) + k * B + V * (D * M)
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (4 * H / ε)] with x hx cut
  intro A w b nw small lo bound
  have px := zero_lt_one.trans_le hx
  have pb : 0 < b / 4 := by
    have : 0 < b := lt_of_lt_of_le (by positivity) lo
    positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pb).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul pb.le]
  apply bound.trans
  unfold highPrice
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have first : (6 * x ^ 2 + 3) * C * (D * w) ≤ 9 * C * (D * M) * x ^ 28 := by
    calc
      _ ≤ (9 * x ^ 2) * C * (D * (M * x ^ 18)) := by
        gcongr
        nlinarith
      _ = 9 * C * (D * M) * x ^ 20 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity)
  have second : k * (1 / x ^ 6) * (B * x ^ 34) = k * B * x ^ 28 := by field_simp
  have third : V * (D * w) ≤ V * (D * M) * x ^ 28 := by
    calc
      _ ≤ V * (D * (M * x ^ 18)) := by gcongr
      _ = V * (D * M) * x ^ 18 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity)
  apply le_trans (b := H * x ^ 28)
  · unfold H
    unfold D at first third ⊢
    linarith only [first,second,third]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 4)) (by positivity))
  field_simp
  linarith [(div_le_iff₀ pe).mp cut]

end SquarePacking.WastedSpace.SharpWaste.Gap
