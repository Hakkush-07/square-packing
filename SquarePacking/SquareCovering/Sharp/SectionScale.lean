module

public import SquarePacking.SquareCovering.Profile.Envelope
import Mathlib.Tactic.Linarith

/-! # The straight-section criterion through both non-grid ranges -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

open Profile

variable {L δ q D : ℝ}

/-- Each of the four ratios controlling the block errors is large as
soon as the normalized distance from the grid transition is large. -/
theorem ratios (hl : 1 ≤ L) (hd : 0 ≤ δ) (one : δ ≤ 1)
    (far : 1 ≤ δ * L ^ (5 / 8 : ℝ)) :
    let P := δ * L ^ (5 / 8 : ℝ)
    P ≤ L ^ 5 * δ ^ 8 ∧ P ≤ L ^ 4 * δ ^ 2 ∧ P ≤ L ^ 2 * δ ^ 3 ∧ P ≤ L := by
  have hp := zero_lt_one.trans_le hl
  have a : δ * L ^ (5 / 8 : ℝ) ≤ L ^ 2 * δ ^ 3 := by
    apply (le_self_pow₀ far (by decide : 3 ≠ 0)).trans
    rw [mul_pow, ← Real.rpow_mul_natCast hp.le, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le hl (by norm_num :
      (5 / 8 : ℝ) * ↑(3 : ℕ) ≤ 2)).trans_eq (Real.rpow_natCast _ 2)
  refine ⟨?_, a.trans ?_, a, ?_⟩
  · apply (le_self_pow₀ far (by decide : 8 ≠ 0)).trans
    rw [mul_pow, ← Real.rpow_mul_natCast hp.le, mul_comm]
    norm_num
  · exact mul_le_mul (pow_le_pow_right₀ hl (by decide))
      (pow_le_pow_of_le_one hd one (by decide)) (by positivity) (by positivity)
  · exact (mul_le_of_le_one_left (by positivity) one).trans
      ((Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (5 / 8 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))

/-- A single threshold suffices for the two powers in the envelope.
In particular the choice is uniform in the fractional part of the side. -/
theorem section_scale (hq : 0 < q) (big : 1 ≤ D) :
    ∃ T ≥ (1 : ℝ), ∀ {L δ : ℝ}, 1 ≤ L → 0 ≤ δ → δ ≤ 1 → T ≤ δ * L ^ (5 / 8 : ℝ) →
      ∃ A, D * envelope L δ ≤ A ∧ 1 ≤ A ∧
        A ≤ q ^ 3 * δ * L ∧ 8 * A ^ 3 ≤ q ^ 5 * δ * L ^ 2 := by
  let lin (r : ℕ) := D ^ r / (q ^ 3) ^ r
  let cub (r : ℕ) := (8 * D ^ 3) ^ r / (q ^ 5) ^ r
  refine ⟨max 1 (max (max (lin 11) (cub 11)) (max (lin 5) (cub 5))), le_max_left ..,
    fun {L δ} hl hd one far => ?_⟩
  simp only [max_le_iff] at far
  have hp := zero_lt_one.trans_le hl
  have pd := zero_lt_one.trans_le big
  obtain ⟨a, b, c, e⟩ := ratios hl hd one far.1
  let M := L ^ (6 / 11 : ℝ) * δ ^ (3 / 11 : ℝ)
  let N := L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)
  have hm : M ^ 11 = L ^ 6 * δ ^ 3 := middle_pow hp.le hd
  have hn : N ^ 5 = L ^ 3 * δ ^ 2 := outer_pow hp.le hd
  have large : 1 ≤ N := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by unfold N; positivity)
    rw [one_pow, hn]
    exact (far.1.trans c).trans (mul_le_mul (pow_le_pow_right₀ hl (by decide))
      (pow_le_pow_of_le_one hd one (by decide)) (by positivity) (by positivity))
  refine ⟨D * max M N, mul_le_mul_of_nonneg_left (min_le_right ..) pd.le,
    one_le_mul_of_one_le_of_one_le big (large.trans (le_max_right ..)), ?_⟩
  rcases max_choice M N with eq | eq <;> rw [eq]
  · constructor
    · have w := (div_le_iff₀' (show 0 < (q ^ 3) ^ 11 by positivity)).mp (far.2.1.1.trans a)
      apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) (by positivity)
      rw [mul_pow, hm]
      linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ L ^ 6 * δ ^ 3 by positivity)]
    · have w := (div_le_iff₀' (show 0 < (q ^ 5) ^ 11 by positivity)).mp (far.2.1.2.trans b)
      apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) (by positivity)
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul M, mul_comm 3 11, pow_mul, hm]
      linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ (L ^ 6 * δ ^ 3) ^ 3 by positivity)]
  · constructor
    · have w := (div_le_iff₀' (show 0 < (q ^ 3) ^ 5 by positivity)).mp (far.2.2.1.trans c)
      apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
      rw [mul_pow, hn]
      linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ L ^ 3 * δ ^ 2 by positivity)]
    · have w := (div_le_iff₀' (show 0 < (q ^ 5) ^ 5 by positivity)).mp (far.2.2.2.trans e)
      apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul N, mul_comm 3 5, pow_mul, hn]
      linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ (L ^ 3 * δ ^ 2) ^ 3 by positivity),
        mul_le_mul_of_nonneg_left one (show 0 ≤ (q ^ 5) ^ 5 * L ^ 10 * δ ^ 5 by positivity)]

end SquarePacking.SquareCovering.Sharp
