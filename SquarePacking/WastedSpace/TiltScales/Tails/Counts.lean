module

public import SquarePacking.WastedSpace.TiltScales.Tails.Outer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing the stack counts with the required tail orders -/

@[expose] public section
noncomputable section

open Filter Set

namespace SquarePacking.WastedSpace.Tails

open Real

def coefficient (F K : ℝ) := 1 / (F ^ 6 * (6 * √K ^ 3))

theorem fraction {F K : ℝ} (fp : 0 < F) (kp : 0 < K) : 0 < coefficient F K := by
  unfold coefficient
  positivity

theorem sqrt_cube {x : ℝ} (xp : 0 ≤ x) : x ^ (3 / 2 : ℝ) = √x ^ 3 := by
  rw [sqrt_eq_rpow, ← Real.rpow_mul_natCast xp]
  norm_num

variable {L v F K x y : ℝ}

theorem patch_count (hl : 0 < L) (hv : scale L = v) (fp : 0 < F) (kp : 0 < K)
    (xp : 0 < x) (yp : 0 < y) (le : y ≤ K * x) :
    coefficient F K * cost L ^ 2 ≤
      ((v / F) ^ 6 / (6 * √y ^ 3)) * x ^ (3 / 2 : ℝ) := by
  rw [sqrt_cube xp.le, ← (powers hl).2.1, hv, coefficient]
  have a := Real.sqrt_le_sqrt le
  rw [Real.sqrt_mul kp.le] at a
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) a 3
  rw [mul_pow] at b
  field_simp
  linarith only [b, mul_le_mul_of_nonneg_left b (pow_nonneg (sq_nonneg v) 3)]

theorem base_count (hl : 0 < L) (hv : scale L = v) (big : 1 ≤ F) (hk : 1 ≤ K) :
    coefficient F K * cost L ^ 2 ≤ v ^ 9 / 2 * threshold L (2 / 5) ^ (3 / 2 : ℝ) := by
  have vp : 0 < v := hv ▸ Real.rpow_pos_of_pos hl _
  have h : 1 ≤ √K := Real.one_le_sqrt.mpr hk
  have a : coefficient F K ≤ 1 / 2 := by
    unfold coefficient
    have b : 2 ≤ F ^ 6 * (6 * √K ^ 3) := by
      linarith [mul_le_mul (one_le_pow₀ big (n := 6)) (one_le_pow₀ h (n := 3))
        (by norm_num) (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) b
  rw [sqrt_cube (threshold_pos hl _).le, (powers hl).2.2.1, ← (powers hl).2.1, hv,
    Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq vp.le]
  apply (mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans_eq
  field_simp

/-- Strictly below the endpoint, each fixed threshold eventually pays
for the height rounding even after dividing the auxiliary scale by F. -/
theorem ready {B : Finset ℝ} (valid : Valid B) (F K : ℝ) :
    ∀ᶠ L in atTop, ∀ b ∈ B, K * threshold L b < 1 / 4000000 ∧
      (b ≠ 2 / 5 → F ^ 2 * threshold L (2 / 5) < threshold L b) := by
  apply (eventually_all_finset B).mpr
  intro b hb
  have tiny := (small (valid b hb).1).const_mul K
  have a := tiny.eventually (gt_mem_nhds (show K * 0 < 1 / 4000000 by norm_num))
  by_cases e : b = 2 / 5
  · exact a.mono fun _ h => ⟨h,fun he => (he e).elim⟩
  filter_upwards [a, separate (lt_of_le_of_ne (valid b hb).2 e) (F ^ 2)] with L ht hs
  exact ⟨ht,fun _ => hs⟩

theorem enough {b : ℝ} (hl : 0 < L) (hv : scale L = v) (fp : 0 < F)
    (h : F ^ 2 * threshold L (2 / 5) < threshold L b) (lo : threshold L b ≤ |x|) :
    1 ≤ v / F * √|x| := by
  have vp : 0 < v := hv ▸ Real.rpow_pos_of_pos hl _
  rw [(powers hl).2.2.1, hv] at h
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [one_pow, mul_pow, Real.sq_sqrt (abs_nonneg x)]
  have a := h.le.trans lo
  field_simp at a ⊢
  linarith

end SquarePacking.WastedSpace.Tails
