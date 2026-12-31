module

public import SquarePacking.SquareCovering.Rigidity.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction of the covering lower bound to the energy below one tilt scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Control

/-- The scale `u` is free above a constant multiple of the mean cost
`A / L`. No lower bound on the distance to the next integer is needed. -/
theorem localize :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L A u : ℝ},
      1 ≤ L → Covers t (rect L L) → 1 ≤ A → (n : ℝ) - L ^ 2 ≤ A →
      0 < u → u ≤ 1 → K * A ≤ u * L →
      L * (⌈L⌉₊ - L) ≤ 8 * energy t L u + K * (A + u * A ^ 2) := by
  obtain ⟨P, hp, test⟩ := mesh_stripe
  obtain ⟨C, hc, bound⟩ := exists_control
  let D := 32 * P + 1
  have hd : 0 < D := by unfold D; positivity
  let K := 4 * (D + 1) + 8 * C + 8 * P + 16 * (D + 1) * C
  have dc := mul_pos hd hc
  have ks : 4 * (D + 1) ≤ K := by unfold K; linarith only [hp, hc, dc]
  have kc : 8 * C ≤ K := by unfold K; linarith only [hd, hp, hc, dc]
  have kp : 8 * P ≤ K := by unfold K; linarith only [hd, hc, dc]
  have kt : 16 * (D + 1) * C ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨K, by unfold K; positivity, fun {n t L A u} hl c ha he hu one side => ?_⟩
  have l := zero_le_one.trans hl
  have a := zero_lt_one.trans_le ha
  obtain ⟨f, h, cost⟩ := bound l c
  have pay := cost.trans (mul_le_mul_of_nonneg_left he hc.le)
  let m := ⌈D * A⌉₊
  have lo : D * A ≤ m := Nat.le_ceil _
  have hi : (m : ℝ) ≤ (D + 1) * A := by
    unfold m
    linarith only [Nat.ceil_lt_add_one (mul_pos hd a).le, ha]
  have hs : 0 < (m : ℝ) := (mul_pos hd a).trans_le lo
  have room : 4 * (m : ℝ) ≤ L := by
    linarith only [hi, mul_le_mul_of_nonneg_right ks a.le, side, mul_le_mul_of_nonneg_right one l]
  have cheap : 4 * (∫ y, row f y) ≤ u / 2 * L := by
    rw [h.rows.2]
    linarith only [pay, mul_le_mul_of_nonneg_right kc a.le, side]
  obtain ⟨s, mass, keep⟩ := good_blocks hs room (half_pos hu) h.rows.1 h.row_nonneg cheap
  let δ := (⌈L⌉₊ : ℝ) - L
  have gap : 0 ≤ δ := sub_nonneg.mpr (Nat.le_ceil L)
  have stripe := test hl c (cutoff_lip hs s) (cutoff_range _ _)
  have tail := weighted_tail h l c hs (half_pos hu) keep
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at tail
  have big : 8 * (4 * (u / 2 * m) * ∫ p, f p) ≤ K * (u * A ^ 2) := by
    have b := mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ u / 2))
      pay (integral_nonneg h.nonneg) (by positivity)
    linarith only [b, mul_le_mul_of_nonneg_right kt (by positivity : 0 ≤ u * A ^ 2)]
  have small : P * (4 / m) * ((n : ℝ) - L ^ 2) ≤ 1 / 8 := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hs]
    unfold D at lo
    linarith only [lo, a, mul_le_mul_of_nonneg_left he hp.le]
  have err := mul_le_mul_of_nonneg_left small (mul_nonneg gap l)
  have main := mul_le_mul_of_nonneg_left mass gap
  change δ * _ ≤ _ + P * (1 + δ * (4 / (m : ℝ)) * L) * ((n : ℝ) - L ^ 2) at stripe
  change L * δ ≤ _
  linarith only [stripe, tail, main, err, big, mul_le_mul_of_nonneg_right kp a.le,
    mul_le_mul_of_nonneg_left he hp.le]

/-- At the scale `A = B³`, the entire obstruction outside angles
of size `B⁻²` costs at most a constant times `B⁵`. -/
theorem critical :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L B : ℝ},
      1 ≤ L → Covers t (rect L L) → 1 ≤ B → (n : ℝ) - L ^ 2 ≤ B ^ 3 →
      L * (⌈L⌉₊ - L) ≤ 8 * energy t L (1 / B ^ 2) + K * B ^ 5 := by
  obtain ⟨C, hc, run⟩ := localize
  refine ⟨2 * C, by positivity, fun {n t L B} hl c hb he => ?_⟩
  have l := zero_le_one.trans hl
  have b := zero_lt_one.trans_le hb
  have h2 := one_le_pow₀ hb (n := 2)
  rcases le_or_gt (C * B ^ 5) L with far | near
  · have side : C * B ^ 3 ≤ 1 / B ^ 2 * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [far]
    apply (run hl c (one_le_pow₀ hb) he (by positivity)
      (div_le_one_of_le₀ h2 (by positivity)) side).trans
    have eq : 1 / B ^ 2 * (B ^ 3) ^ 2 = B ^ 4 := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      ring
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide : 3 ≤ 5)) hc.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide : 4 ≤ 5)) hc.le]
  · have gap : (⌈L⌉₊ : ℝ) - L ≤ 1 := by linarith only [Nat.ceil_lt_add_one l]
    linarith only [mul_le_mul_of_nonneg_left gap l, near, l, energy_nonneg t L (1 / B ^ 2)]

end Rigidity

end SquarePacking.SquareCovering
