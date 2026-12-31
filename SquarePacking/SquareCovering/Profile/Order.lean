module

public import SquarePacking.SquareCovering.Profile.Envelope
public import SquarePacking.SquareCovering.Profile.Gap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The three ranges of covering excess -/

@[expose] public section
noncomputable section

open Filter Asymptotics
open scoped ENNReal

namespace SquarePacking.SquareCovering

open Profile

namespace Profile

/-- Adjacent formulas agree at both endpoints. -/
theorem transitions {L : ℝ} (hl : 1 ≤ L) :
    let x := L ^ (-(5 / 8) : ℝ)
    let y := L ^ (-(3 / 7) : ℝ)
    envelope L x = L ^ (3 / 8 : ℝ) ∧ envelope L y = L ^ (3 / 7 : ℝ) ∧
      envelope L x = L ^ (6 / 11 : ℝ) * x ^ (3 / 11 : ℝ) ∧
      envelope L y = L ^ (6 / 11 : ℝ) * y ^ (3 / 11 : ℝ) := by
  intro x y
  have l := zero_lt_one.trans_le hl
  have xy : x ≤ y := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  refine ⟨?_, ?_, middle l le_rfl xy, middle l xy le_rfl⟩
  · rw [first l (Real.rpow_pos_of_pos l _).le le_rfl]
    exact (congrArg (· * L ^ (-(5 / 8) : ℝ)) (Real.rpow_one L).symm).trans
      (by rw [← Real.rpow_add l]; norm_num)
  · rw [last hl le_rfl]
    rw [← Real.rpow_mul l.le, ← Real.rpow_add l]
    norm_num

private theorem invert {L E δ C : ℝ} (hl : 0 < L) (hd : 0 ≤ δ) (he : 0 ≤ E) (hc : 0 < C)
    (bound : L * δ ≤ C * (E + min (E ^ (11 / 3 : ℝ) / L) (E ^ (5 / 2 : ℝ) / √L))) :
    envelope L δ ≤ (2 * C + 1) * E := by
  let A := 2 * C + 1
  have ha : 1 ≤ A := by unfold A; linarith
  have ap := zero_lt_one.trans_le ha
  rcases le_or_gt (L * δ) (A * E) with low | high
  · exact (min_le_left ..).trans low
  have nonlinear : L * δ ≤ A * min (E ^ (11 / 3 : ℝ) / L) (E ^ (5 / 2 : ℝ) / √L) := by
    unfold A at high ⊢
    linarith only [high, bound, he,
      show 0 ≤ min (E ^ (11 / 3 : ℝ) / L) (E ^ (5 / 2 : ℝ) / √L) from
        le_min (by positivity) (by positivity)]
  rw [mul_min_of_nonneg _ _ ap.le, ← mul_div_assoc, ← mul_div_assoc, le_min_iff,
    le_div_iff₀ hl, le_div_iff₀ (Real.sqrt_pos.mpr hl)] at nonlinear
  change envelope L δ ≤ A * E
  apply (min_le_right ..).trans
  apply max_le
  · apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) (by positivity)
    have x := pow_le_pow_left₀ (by positivity) nonlinear.1 3
    rw [mul_pow A, ← Real.rpow_mul_natCast he, show (11/3 : ℝ) * ↑(3 : ℕ) = ↑(11 : ℕ) by
      norm_num, Real.rpow_natCast] at x
    rw [middle_pow hl.le hd, mul_pow A]
    linarith only [x, mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide : 3 ≤ 11))
      (pow_nonneg he 11)]
  · apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    have x := pow_le_pow_left₀ (by positivity) nonlinear.2 2
    rw [mul_pow A, ← Real.rpow_mul_natCast he, show (5/2 : ℝ) * ↑(2 : ℕ) = ↑(5 : ℕ) by
      norm_num, Real.rpow_natCast, mul_pow, Real.sq_sqrt hl.le] at x
    rw [outer_pow hl.le hd, mul_pow A]
    linarith only [x, mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide : 2 ≤ 5))
      (pow_nonneg he 5)]

end Profile

/-- This direction is uniform over all positive orientation budgets. -/
theorem profile_lower :
    ∃ C > (0 : ℝ), ∀ {b : ℕ∞} {L : ℝ}, 1 ≤ b → 1 ≤ L → profile L ≤ C * excess b L := by
  obtain ⟨C, hc, bound⟩ := excess_gap
  refine ⟨2 * C + 1, by positivity, fun {b L} hb hl => ?_⟩
  exact invert (zero_lt_one.trans_le hl) (sub_nonneg.mpr (Nat.le_ceil _))
    (excess_nonneg hb (zero_le_one.trans hl)) hc (bound hb hl)

theorem profile_nonneg {L : ℝ} (hl : 0 ≤ L) : 0 ≤ profile L :=
  envelope_nonneg hl (sub_nonneg.mpr (Nat.le_ceil _))

@[simp] theorem profile_integer (k : ℕ) : profile k = 0 := by
  apply le_antisymm _ (profile_nonneg (by positivity))
  apply (min_le_left ..).trans
  simp

/-- The grid minimizes the order of excess in the first range. This
comparison concerns area and does not specify when a tile can be saved. -/
theorem grid_order :
    ∃ K > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ⌈L⌉₊ - L ≤ L ^ (-(5 / 8) : ℝ) →
      ((⌈L⌉₊ : ℝ) ^ 2 - L ^ 2) ≤ K * excess ⊤ L := by
  obtain ⟨C, hc, bound⟩ := profile_lower
  refine ⟨3 * C, by positivity, fun {L} hl small => ?_⟩
  have l := zero_lt_one.trans_le hl
  have g := sub_nonneg.mpr (Nat.le_ceil L)
  have b := bound (b := ⊤) le_top hl
  rw [profile, first l g small] at b
  have sum : (⌈L⌉₊ : ℝ) + L ≤ 3 * L := by linarith [Nat.ceil_lt_add_one l.le]
  linarith only [b, mul_le_mul_of_nonneg_right sum g]

/-- A uniform two-sided comparison on the real half-line, including
integer sides where both functions vanish. The construction allows the
number of orientations to depend on the side. -/
theorem profile_theta : excess ⊤ =Θ[atTop] profile := by
  obtain ⟨C, hc, bound⟩ := profile_lower
  constructor
  · apply IsBigO.of_bound 3000000000000
    filter_upwards [eventually_ge_atTop (10 ^ 80 : ℝ)] with L large
    have hl : 0 ≤ L := by linarith only [large]
    rw [Real.norm_of_nonneg (excess_nonneg le_top hl), Real.norm_of_nonneg (profile_nonneg hl)]
    exact profile_upper large
  · apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hl
    rw [Real.norm_of_nonneg (profile_nonneg (zero_le_one.trans hl)),
      Real.norm_of_nonneg (excess_nonneg le_top (zero_le_one.trans hl))]
    exact bound le_top hl

end SquarePacking.SquareCovering
