module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StripTolerance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the outward span and its separation from the return test -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Real

theorem outward_direction {x L H V M W z l u : ℝ} (hx : 1 ≤ x)
    (ph : 0 ≤ H) (pv : 0 ≤ V) (side : L = x ^ 30)
    (big : 8 * (H + 14 + 2 * V * M) ≤ x) (waste : W ≤ M * x ^ 18)
    (far : z + L / 8 ≤ l ∨ u + L / 8 ≤ z) :
    ∃ sign : ℝ, |sign| = 1 ∧ ∀ a ∈ Icc l u, L / 8 ≤ sign * (a - z) ∧
      (H + 14) * x ^ 12 + 2 * (V * W) ≤ sign * (a - z) := by
  have pos := zero_lt_one.trans_le hx
  have bound : (H + 14) * x ^ 12 + 2 * (V * W) ≤ L / 8 := by
    rw [side]
    have scale := big.trans (le_self_pow₀ hx (by decide : 12 ≠ 0))
    linarith only [mul_le_mul_of_nonneg_left waste pv,
      mul_le_mul_of_nonneg_right scale (pow_nonneg pos.le 18),
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 12 ≤ 18))
        (by positivity : 0 ≤ H + 14)]
  rcases far with left|right
  · exact ⟨1,abs_one,fun _ ha => by constructor <;> linarith [ha.1]⟩
  exact ⟨-1,by norm_num,fun _ ha => by constructor <;> linarith [ha.2]⟩

theorem strip_step {x a θ m σ τ : ℝ} (hx : 2 ≤ x) (pt : 0 < θ) (ma : 1 ≤ m * a)
    (large : m * a / θ ≤ x) (rate : σ ≤ θ / (m * a)) (time : τ ≤ θ / (m * a)) :
    let w := x ^ 12 / (m * a)
    τ * x ^ 12 ≤ θ * w ∧ σ * x ^ 12 ≤ θ * w ∧ x ^ 3 ≤ θ * w ∧ 4 ≤ θ * w := by
  intro w
  have pos : 0 < x := by linarith
  have one : 1 ≤ x := by linarith
  have mul : θ / (m * a) * x ^ 12 = θ * w := by unfold w; ring
  have h : x ^ 3 ≤ θ * w := by
    unfold w
    rw [← mul_div_assoc,le_div_iff₀ (zero_lt_one.trans_le ma)]
    have a := (div_le_iff₀' pt).mp (large.trans (le_self_pow₀ one (by decide : 9 ≠ 0)))
    linarith only [mul_le_mul_of_nonneg_right a (pow_nonneg pos.le 3)]
  exact ⟨(mul_le_mul_of_nonneg_right time (pow_nonneg pos.le 12)).trans_eq mul,
    (mul_le_mul_of_nonneg_right rate (pow_nonneg pos.le 12)).trans_eq mul,h,
    le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 3)
      ((pow_le_pow_left₀ (by norm_num) hx 3).trans h)⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
