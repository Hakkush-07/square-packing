module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Face
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Replacing signed angles by face slopes

The extra power of the cap size will be used before summing over a row.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

theorem tangent_error {x δ : ℝ} (hx : |x| ≤ δ) (hs : δ ≤ 1 / 2) :
    |Real.tan x| ≤ 2 * |x| ∧ |x - Real.tan x| ≤ 3 * δ * |x| := by
  have a : |1 - Real.cos x| ≤ |x| := by simpa using Real.abs_cos_sub_cos_le 0 x
  have c : 1 / 2 ≤ Real.cos x := by linarith [(abs_le.mp a).2]
  have pc : 0 < Real.cos x := by linarith
  have n := abs_nonneg x
  have u : |Real.tan x| ≤ 2 * |x| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos pc, div_le_iff₀ pc]
    linarith only [Real.abs_sin_le_abs (x := x), mul_le_mul_of_nonneg_left c n]
  refine ⟨u, ?_⟩
  have eq : x - Real.tan x = x - Real.sin x + Real.tan x * (Real.cos x - 1) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    ring
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_sub_comm (Real.cos x)]
  have sq : |x| ^ 2 ≤ δ := by nlinarith
  linarith only [Real.abs_sub_sin_le x, mul_le_mul u a (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right sq n, mul_le_mul_of_nonneg_right hx n, sq_nonneg |x|]

end SquarePacking.WastedSpace.SharpWaste.Charging
