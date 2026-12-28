module

public import SquarePacking.Finite.FiveUnits
public import SquarePacking.Finite.FiveUnits.Weights
import Mathlib.Tactic.Linarith

/-! # A short perimeter test for the first part of each grid interval

Use the unweighted inequality up to tilt 0.047. A hypothetical packing
beating the shifted area bound has waste below eight times its offset.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.Simple

/-- The perimeter budget and the first flux inequality, with the
nonnegative tail dropped and projection energy bounded by the budget squared. -/
def Flux (L E r : ℝ) : Prop :=
  ∃ p : ℝ → ℝ, IntervalIntegrable p volume 0 0.047 ∧
    (∫ t in (0 : ℝ)..0.047, p t) ≤ 2.2 * E ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 0.047), 0 ≤ p t ∧
      L - E / r ≤ (1 + 2.006 * t) * p t + 0.502 * (2.2 * E) ^ 2 / (1 - r)

theorem perimeter {L E r : ℝ} (h : Flux L E r) (he : 0 ≤ E)
    (small : E ≤ 8 * r) (hr : 0 < r) (hi : r < 0.24) :
    L ≤ 8 + 411 * r + 205 * r ^ 2 := by
  obtain ⟨p, hp, budget, step⟩ := h
  have cost : E / r ≤ 8 := (div_le_iff₀ hr).mpr small
  have energy : 0.502 * (2.2 * E) ^ 2 / (1 - r) ≤ 205 * r ^ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - r)).mpr
    linarith only [pow_le_pow_left₀ he small 2, sq_nonneg r,
      mul_le_mul_of_nonneg_left hi.le (sq_nonneg r)]
  have bound : (∫ _ in (0 : ℝ)..0.047, L - 8 - 205 * r ^ 2) ≤
      ∫ t in (0 : ℝ)..0.047, 1.095 * p t := by
    apply intervalIntegral.integral_mono_ae_restrict (by norm_num) intervalIntegrable_const
      (hp.const_mul 1.095)
    filter_upwards [step, ae_restrict_mem measurableSet_Icc] with t ht hu
    linarith only [cost, energy, ht.2, ht.1, mul_le_mul_of_nonneg_right hu.2 ht.1]
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at bound
  linarith only [bound, budget, small, hr]

/-- The full list still needing one fixed profile, before any pruning. -/
def Remaining (k m : ℕ) : Prop :=
  21 ≤ k ∧ k < 120 ∧ 2 ≤ m ∧ 3 * m < k ∧ (k - 8) * (2 * k - 8) < 464 * m

theorem remaining {k m : ℕ} {r E : ℝ} (hk : 21 ≤ k) (hm : 1 ≤ m)
    (outside : ¬FiveUnits.Range k m) (hr : 0 < r) (he : 0 ≤ E)
    (small : E < 8 * r) (offset : (2 * (k : ℝ) - 8) * r < m)
    (flux : Flux (k + r) E r) : Remaining k m := by
  have third : k ≤ 146 → 3 * m < k :=
    fun h => lt_of_not_ge fun a => outside (.inr (.inr (.inl ⟨h, a⟩)))
  have hk' : 21 ≤ (k : ℝ) := by exact_mod_cast hk
  have hi : r < 0.24 := by
    by_contra! h
    have low := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * (k : ℝ) - 8 by linarith)
    rcases lt_or_ge k 120 with a | a
    · have b : 3 * (m : ℝ) < k := by exact_mod_cast third (by omega)
      linarith only [hk', low, b, offset]
    · have b : 266 * m ≤ 123 * k := le_of_not_gt fun c => outside (.inr (.inl c))
      have b' : 266 * (m : ℝ) ≤ 123 * k := by exact_mod_cast b
      have a' : 120 ≤ (k : ℝ) := by exact_mod_cast a
      linarith only [low, b', a', offset]
  have test := perimeter flux he small.le hr hi
  have size : (k : ℝ) - 8 < 464 * r := by
    linarith only [test, hr, mul_lt_mul_of_pos_left hi hr]
  have cut : k < 120 := by exact_mod_cast (show (k : ℝ) < 120 by linarith only [size, hi])
  refine ⟨hk, cut, ?_, third (by omega), ?_⟩
  · by_contra! h
    have one : (m : ℝ) = 1 := by exact_mod_cast (show m = 1 by omega)
    have low := mul_le_mul_of_nonneg_right hk' hr.le
    have tiny : r ≤ 0.03 := by linarith only [one, offset, low, hr]
    linarith only [test, hk', hr, tiny, pow_le_pow_left₀ hr.le tiny 2]
  · have b := mul_lt_mul_of_pos_right size (show 0 < 2 * (k : ℝ) - 8 by linarith)
    have goal : (↑(k - 8 : ℕ) : ℝ) * ↑(2 * k - 8 : ℕ) < 464 * (m : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      linarith only [b, offset]
    exact_mod_cast goal

end SquarePacking.Finite.Simple
