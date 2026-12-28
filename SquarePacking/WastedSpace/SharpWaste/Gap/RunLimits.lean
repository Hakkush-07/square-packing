module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SectionRuns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the tolerances for two intervals
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {B η τ C M σ x W : ℝ}

theorem run_losses (pc : 0 < C) (pm : 0 < M) (pη : 0 < η) (pt : 0 < τ)
    (small : σ * (τ + 9) ≤ η * τ / 2) (hx : 1 ≤ x)
    (large : 2 * (C * M * τ + 3 * M) / (η * τ) ≤ x) (w : W ≤ M * x ^ 18) :
    σ * x ^ 24 + C * W + 3 * (3 * σ * x ^ 36 + W) / (τ * x ^ 12) ≤ η * x ^ 24 := by
  have px := zero_lt_one.trans_le hx
  have h := (div_le_iff₀ (by positivity)).mp (large.trans
    (le_self_pow₀ hx (by decide : 6 ≠ 0)))
  have h' := w.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx
    (by decide : 18 ≤ 30)) pm.le)
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ x ^ 36),
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x ^ 30),h',
    mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ C * τ * x ^ 12)]

theorem cut_room {L : ℝ} (side : L = x ^ 30) (hx : 1 ≤ x) (big : 8 * B ≤ x) :
    B * x ^ 12 ≤ L / 8 := by
  have h := big.trans (le_self_pow₀ hx (by decide : 18 ≠ 0))
  rw [side]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x ^ 12)]

end SquarePacking.WastedSpace.SharpWaste.Gap
