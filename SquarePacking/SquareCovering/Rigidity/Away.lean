module

public import SquarePacking.SquareCovering.Rigidity.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From one-band control to a uniform lower bound away from the next integer -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

/-- It suffices to control one band at a time. The constant and the
threshold in the conclusion are independent of the orientation budget
and of the fractional part, subject to the stated gap `δ`. -/
theorem BandEstimate.away {K u₀ : ℝ} (bands : BandEstimate K u₀) (hk : 0 < K)
    (hu : 0 < u₀) {δ : ℝ} (hd : 0 < δ) :
    ∃ c > (0 : ℝ), ∀ᶠ L : ℝ in atTop, δ ≤ ⌈L⌉₊ - L →
      ∀ {b : ℕ∞}, 1 ≤ b → c * L ^ (3 / 5 : ℝ) ≤ excess b L := by
  obtain ⟨M, hm, test⟩ := critical
  let C := 8 * (1 + 4 * (K * 3)) + M
  have hc : 0 < C := by unfold C; positivity
  let d := min 1 (δ / (2 * C))
  have pos : 0 < d := lt_min zero_lt_one (by positivity)
  have low : C * d ^ 5 < δ := by
    have le : d ≤ δ / (2 * C) := min_le_right ..
    have small : d ^ 5 ≤ d := pow_le_of_le_one pos.le (min_le_left ..) (by decide)
    linarith only [hd, (le_div_iff₀ (by positivity)).mp le,
      mul_le_mul_of_nonneg_left small hc.le]
  refine ⟨d ^ 3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((1 / d ^ 6) ^ 5),
    eventually_ge_atTop ((1 / (u₀ * d)) ^ 5)] with L hl big start gap b hb
  let x := L ^ ((5 : ℝ)⁻¹)
  let B := d * x
  have l := zero_lt_one.trans_le hl
  have px : 0 < x := by unfold x; positivity
  have eq : x ^ 5 = L := by
    simpa [x] using Real.rpow_inv_natCast_pow l.le (by decide : 5 ≠ 0)
  have root (a : ℝ) (ha : 0 ≤ a) (bnd : a ^ 5 ≤ L) : a ≤ x :=
    (pow_le_pow_iff_left₀ ha px.le (by decide : 5 ≠ 0)).mp (bnd.trans_eq eq.symm)
  have side : L ≤ B ^ 6 := by
    have bound := (div_le_iff₀ (by positivity)).mp (root _ (by positivity) big)
    unfold B
    linarith only [eq, mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ x ^ 5)]
  have one : 1 ≤ B :=
    (pow_le_pow_iff_left₀ zero_le_one (mul_pos pos px).le (by decide : 6 ≠ 0)).mp
      (by rw [one_pow]; exact hl.trans side)
  have scale : 1 / B ^ 2 ≤ u₀ := by
    have bound := (div_le_iff₀ (by positivity)).mp (root _ (by positivity) start)
    apply (div_le_iff₀ (by positivity)).mpr
    have aux : 1 ≤ u₀ * B := by unfold B; linarith only [bound]
    exact aux.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ one (by decide)) hu.le)
  have cube : d ^ 3 * L ^ (3 / 5 : ℝ) = B ^ 3 := by
    unfold B x
    rw [mul_pow, ← Real.rpow_mul_natCast l.le]
    norm_num
  rw [cube]
  obtain ⟨t, c, _⟩ := number_attained hb L
  by_contra! small
  have cut := bands.critical_energy hk hl c one small.le side scale
  have far : L * (⌈L⌉₊ - L) ≤ C * B ^ 5 := by
    unfold C
    linarith only [test hl c one small.le, cut]
  unfold B at far
  rw [mul_pow, eq] at far
  linarith only [far, mul_lt_mul_of_pos_right low l, mul_le_mul_of_nonneg_left gap l.le]

end Rigidity

end SquarePacking.SquareCovering
