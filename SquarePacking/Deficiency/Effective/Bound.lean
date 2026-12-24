module

public import SquarePacking.Deficiency.Effective.Tail
public import SquarePacking.StripMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # An effective lower bound on the deletion threshold

The geometric reductions, the two scalar calculations and the cited
eight-deletion theorem have distinct hypotheses. No monotonicity of
the deletion threshold as a function of board size is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Deficiency.Effective


/-- The cited eight-deletion result of asa.jp after Poojan Vachharajani. -/
def Eight : Prop := ∀ k : ℕ, 24 ≤ k → minimumSide (k ^ 2 - 8) = k

/-- The remaining geometric input from the paper, before the scalar tests. -/
structure Reduction : Prop where
  levels : ∀ d k : ℕ, 9 ≤ d → d ≤ 100 → d < k ^ 2 → minimumSide (k ^ 2 - d) < k →
    ∃ z, Nonempty (Path d k z)
  fourier : ∀ d k : ℕ, 101 ≤ d → d < k ^ 2 → minimumSide (k ^ 2 - d) < k →
    Tail.Estimate d k

/-- The finite tests in verify.py. Only the nine-deletion row needs the
additional cap. For the other rows the checker can ignore it. -/
structure Checks : Prop where
  nine : Rates 9 4030
  middle : ∀ d k : ℕ, 10 ≤ d → d ≤ 100 → 23 ^ 3 * d ^ 8 ≤ (2 * k) ^ 3 →
    ∃ k₀ : ℝ, k₀ ≤ k ∧ Rates d k₀
  tail : Tail.Triangle

private theorem fits {k d : ℕ} : minimumSide (k ^ 2 - d) ≤ k :=
  (minimumSide_mono (Nat.sub_le ..)).trans_eq (minimumSide_sq k)

theorem nine (red : Reduction) (test : Rates 9 4030) {k : ℕ} (hk : 4030 ≤ k) :
    minimumSide (k ^ 2 - 9) = k := by
  apply le_antisymm fits
  by_contra! lt
  obtain ⟨z, ⟨p⟩⟩ := red.levels 9 k (by decide) (by decide) (by nlinarith) lt
  exact no_path test (by exact_mod_cast hk) p

theorem large (red : Reduction) (test : Tail.Triangle) {d k : ℕ}
    (hd : 101 ≤ d) (size : 19 ^ 3 * d ^ 8 ≤ (2 * k) ^ 3) :
    minimumSide (k ^ 2 - d) = k := by
  have dk : d ≤ k := by
    by_contra! small
    have lo : d ^ 3 ≤ d ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
    have h : (2 * k) ^ 3 < (2 * d) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
    rw [mul_pow 2 d] at h
    omega
  apply le_antisymm fits
  by_contra! lt
  exact size.not_gt (Tail.bound test hd (red.fourier d k hd (by nlinarith) lt))

/-- Integer form of the all-grid estimate. -/
theorem integer (eight : Eight) (red : Reduction) (tests : Checks) {k d : ℕ}
    (hk : 2 ≤ k) (size : 23 ^ 3 * d ^ 8 ≤ (2 * k) ^ 3) :
    minimumSide (k ^ 2 - d) = k := by
  by_cases zero : d = 0
  · simp [zero]
  by_cases single : d = 1
  · subst d
    exact StripMeasure.minimumSide_sq_sub_one hk
  have atLeast (b a : ℕ) (bd : b ≤ d) (test : (2 * a) ^ 3 < 23 ^ 3 * b ^ 8) : a < k := by
    by_contra! small
    exact test.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bd 8)).trans
      (size.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ small) 3)))
  by_cases few : d ≤ 8
  · have h := atLeast 2 73 (by omega) (by decide)
    exact le_antisymm fits ((eight k (by omega)).symm.trans_le
      (minimumSide_mono (Nat.sub_le_sub_left few _)))
  by_cases isNine : d = 9
  · subst d
    exact nine red tests.nine (by have := atLeast 9 4030 le_rfl (by decide); omega)
  by_cases mid : d ≤ 100
  · obtain ⟨k₀, le, test⟩ := tests.middle d k (by omega) mid size
    have h := atLeast 10 5337 (by omega) (by decide)
    apply le_antisymm fits
    by_contra! lt
    obtain ⟨z, ⟨p⟩⟩ := red.levels d k (by omega) mid (by nlinarith) lt
    exact no_path test le p
  exact large red tests.tail (by omega)
    ((Nat.mul_le_mul_right _ (by decide : 19 ^ 3 ≤ 23 ^ 3)).trans size)

theorem threshold_iff (d k : ℕ) :
    d ≤ ⌊(2 * (k : ℝ) / 23) ^ (3 / 8 : ℝ)⌋₊ ↔ 23 ^ 3 * d ^ 8 ≤ (2 * k) ^ 3 := by
  rw [Nat.le_floor_iff (by positivity),
    ← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0),
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  rw [div_pow, le_div_iff₀ (by norm_num), mul_comm]
  norm_cast

theorem lower (eight : Eight) (red : Reduction) (tests : Checks) {k : ℕ} (hk : 2 ≤ k) :
    ⌊(2 * (k : ℝ) / 23) ^ (3 / 8 : ℝ)⌋₊ ≤ cStar k := by
  let d := ⌊(2 * (k : ℝ) / 23) ^ (3 / 8 : ℝ)⌋₊
  have eq := integer eight red tests hk ((threshold_iff d k).mp le_rfl)
  have h := (minimumSide_eq_integer_iff (by omega : 0 < k) (Nat.sub_le (k ^ 2) d)).mp eq
  have s := packingDeficiency_eq_cStar_add_one (k := k) (by omega)
  unfold packingDeficiency at s
  change d ≤ cStar k
  omega

theorem comparison (k : ℕ) :
    ⌊2 / 5 * (k : ℝ) ^ (3 / 8 : ℝ)⌋₊ ≤ ⌊(2 * (k : ℝ) / 23) ^ (3 / 8 : ℝ)⌋₊ := by
  apply Nat.floor_mono
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0),
    mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  nlinarith [show 0 ≤ (k : ℝ) ^ 3 by positivity]

end SquarePacking.Deficiency.Effective
