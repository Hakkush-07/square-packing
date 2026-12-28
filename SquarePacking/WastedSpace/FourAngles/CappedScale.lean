module

public import SquarePacking.WastedSpace.FourAngles.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Limiting the reciprocal slope to leave room for both bands -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Real

/-- Choose the smaller of the free optimum and the largest scale guaranteed
to leave room for the rounded band. The last inequality allows either choice
in the estimate for the stacks. -/
theorem capped_scale {X R : ℝ} (big : 32 * 512 ^ 20 ≤ X) (rp : 0 < R) (ru : R ≤ 1) :
    ∃ x : ℝ, 512 ≤ x ∧ scaleFactor R * x^20 ≤ X ∧ 32 * x^16 ≤ X ∧
      X ≤ scaleFactor R * x^20 + 32 * x^16 := by
  let a := scaleFactor R
  have ap : 0 < a := factor_pos rp
  have upper : a ≤ 24 := by
    unfold a scaleFactor
    linarith only [ru, mul_le_mul_of_nonneg_right factor_bounds_root.2 rp.le]
  have xp : 0 ≤ X := le_trans (by norm_num) big
  let u := (X/a) ^ (1/20 : ℝ)
  let v := (X/32) ^ (1/16 : ℝ)
  have up : 0 ≤ u := by unfold u; positivity
  have vp : 0 ≤ v := by unfold v; positivity
  have opt : a * u^20 = X := by
    unfold u
    rw [← rpow_mul_natCast (by positivity : 0 ≤ X/a),
      show (1/20 : ℝ)*(20 : ℕ) = 1 by norm_num, rpow_one, mul_div_cancel₀ _ ap.ne']
  have cap : 32 * v^16 = X := by
    unfold v
    rw [← rpow_mul_natCast (by positivity : 0 ≤ X/32),
      show (1/16 : ℝ)*(16 : ℕ) = 1 by norm_num, rpow_one]
    ring
  have a₁ : 512 ≤ u := by
    apply le_of_pow_le_pow_left₀ (by decide : (20 : ℕ) ≠ 0) up
    apply le_of_mul_le_mul_left _ ap
    linarith only [upper,big,opt]
  have a₂ : 512 ≤ v := by
    apply le_of_pow_le_pow_left₀ (by decide : (16 : ℕ) ≠ 0) vp
    linarith only [big,cap]
  have h := le_min a₁ a₂
  have p : 0 ≤ min u v := le_trans (by norm_num) h
  refine ⟨min u v,h,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p (min_le_left ..) 20) ap.le).trans_eq opt
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p (min_le_right ..) 16)
      (by norm_num : (0 : ℝ) ≤ 32)).trans_eq cap
  · change X ≤ a * (min u v)^20 + 32 * (min u v)^16
    rcases le_total u v with l | l
    · rw [min_eq_left l,opt]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right l,cap]
      exact le_add_of_nonneg_left (by positivity)

/-- Interpolate the leading cost and the reset error separately. -/
theorem weighted_costs {x X R : ℝ} (rp : 0 < R) (xp : 0 ≤ x)
    (opt : scaleFactor R * x ^ 20 ≤ X) (room : 32 * x ^ 16 ≤ X) :
    scaleFactor R * x ^ 12 ≤ scaleFactor R ^ (2 / 5 : ℝ) * X ^ (3 / 5 : ℝ) ∧
    R * x ^ 11 ≤ R ^ (9 / 20 : ℝ) * X ^ (11 / 20 : ℝ) ∧
    5 * x ^ 8 ≤ √X := by
  have ap := factor_pos rp
  have r : R ≤ scaleFactor R := by
    unfold scaleFactor
    linarith only [rp, mul_le_mul_of_nonneg_right factor_bounds_root.1 rp.le]
  have low := (mul_le_mul_of_nonneg_right r (pow_nonneg xp 20)).trans opt
  refine ⟨?_,?_,?_⟩
  · have e := rpow_le_rpow (by positivity) opt (by norm_num : (0 : ℝ) ≤ 3/5)
    rw [mul_rpow ap.le (by positivity), ← rpow_natCast_mul xp,
      show (20 : ℕ) * (3 / 5 : ℝ) = (12 : ℕ) by norm_num, rpow_natCast] at e
    have b := mul_le_mul_of_nonneg_left e
      (by positivity : 0 ≤ scaleFactor R ^ (2 / 5 : ℝ))
    rw [← mul_assoc, ← rpow_add ap, show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num,
      rpow_one] at b
    exact b
  · have e := rpow_le_rpow (by positivity) low (by norm_num : (0 : ℝ) ≤ 11/20)
    rw [mul_rpow rp.le (by positivity), ← rpow_natCast_mul xp,
      show (20 : ℕ) * (11 / 20 : ℝ) = (11 : ℕ) by norm_num, rpow_natCast] at e
    have b := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ R ^ (9 / 20 : ℝ))
    rw [← mul_assoc, ← rpow_add rp, show (9 / 20 : ℝ) + 11 / 20 = 1 by norm_num,
      rpow_one] at b
    exact b
  · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (sqrt_nonneg _)
    rw [sq_sqrt (by linarith only [room,pow_nonneg xp 16] : 0 ≤ X)]
    linarith only [room,pow_nonneg xp 16]

end SquarePacking.WastedSpace.FourAngles
