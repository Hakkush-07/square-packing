module

public import SquarePacking.Finite.FiveUnits
public import SquarePacking.Finite.Growth.Rates
public import SquarePacking.Finite.Growth.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A growing correction to the area bound for nonsquare tile counts

The geometric reduction and the scalar checks are separate inputs.
The small-waste branch reuses the strict five-unit result.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite.Growth

structure Checks : Prop where
  five : FiveUnits.UniformChecks
  finite : ∀ E N : ℝ, 5 < E → E ≤ 101 → 0 < N → N ^ 3 = E → Tests E N
  large : Large.Triangle

/-- Analytic estimates needed only under the respective trial assumptions. -/
structure Reduction (k m : ℕ) : Prop where
  five : FiveUnits.Reduction k m
  finite : ∀ L E N : ℝ, Packing (Fin (k ^ 2 + m)) L L → k < L → L < k + 1 →
    E = L ^ 2 - ((k : ℝ) ^ 2 + m) → 5 < E → E ≤ 101 → 0 < N → N ^ 3 = E →
    14 * N ^ 8 ≤ k → Estimates k (L - k) E N
  large : ∀ L E N : ℝ, Packing (Fin (k ^ 2 + m)) L L → k < L → L < k + 1 →
    E = L ^ 2 - ((k : ℝ) ^ 2 + m) → 101 ≤ E → 0 < N → N ^ 3 = E →
    11 * N ^ 8 ≤ k → Large.Estimate k (L - k) N

/-- Once the first bound forces waste above 101 the Fourier coefficient
applies directly. The comparison uses only integer arithmetic. -/
def denominator (k : ℕ) : ℝ := if 14 ^ 3 * 101 ^ 8 ≤ k ^ 3 then 11 else 14

def correction (k : ℕ) : ℝ := max 5 (((k : ℝ) / denominator k) ^ (3 / 8 : ℝ))

theorem basic_le (k : ℕ) :
    max 5 (((k : ℝ) / 14) ^ (3 / 8 : ℝ)) ≤ correction k := by
  unfold correction
  apply max_le_max le_rfl
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  unfold denominator
  split <;> linarith [Nat.cast_nonneg (α := ℝ) k]

theorem invert {k : ℕ} {E N : ℝ} (hp : 0 < N) (cube : N ^ 3 = E) (five : 5 < E)
    (low : E ≤ 101 → (k : ℝ) < 14 * N ^ 8)
    (high : 101 ≤ E → (k : ℝ) < 11 * N ^ 8) : correction k < E := by
  have bound : (k : ℝ) < denominator k * N ^ 8 := by
    unfold denominator
    split
    next big =>
      apply high
      by_contra! small
      have h := pow_lt_pow_left₀ (low small.le) (Nat.cast_nonneg _) (by decide : 3 ≠ 0)
      rw [mul_pow, ← pow_mul, show 8 * 3 = 3 * 8 by decide, pow_mul, cube] at h
      have huge : (14 : ℝ) ^ 3 * 101 ^ 8 ≤ (k : ℝ) ^ 3 := by exact_mod_cast big
      exact h.not_ge ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith : 0 ≤ E) small.le 8) (by norm_num)).trans huge)
    next =>
      rcases le_or_gt E 101 with l | g
      · exact low l
      · exact (high g.le).trans_le (mul_le_mul_of_nonneg_right (by norm_num) (pow_pos hp 8).le)
  have pos : 0 < denominator k := by unfold denominator; split <;> norm_num
  refine max_lt five ?_
  rw [← pow_lt_pow_iff_left₀ (by positivity) (by linarith) (by decide : 8 ≠ 0),
      ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  rw [div_pow, div_lt_iff₀ (by positivity)]
  have h := pow_lt_pow_left₀ bound (Nat.cast_nonneg _) (by decide : 3 ≠ 0)
  rw [mul_pow, ← pow_mul, show 8 * 3 = 3 * 8 by decide, pow_mul, cube, mul_comm] at h
  exact h

/-- A packing beating the grid in count, strictly below the next side. -/
theorem strict {k m : ℕ} (hk : 610 ≤ k) (hm : 1 ≤ m) (geom : Reduction k m)
    (checks : Checks) {L : ℝ} (p : Packing (Fin (k ^ 2 + m)) L L) (hl : 0 ≤ L)
    (hu : L < k + 1) : (k : ℝ) ^ 2 + m + correction k < L ^ 2 := by
  let E := L ^ 2 - ((k : ℝ) ^ 2 + m)
  have area := FiveUnits.strict hm geom.five (.inr ⟨hk, checks.five⟩) p hl hu
  have five : 5 < E := by unfold E; linarith
  have lo : (k : ℝ) < L := by
    by_contra! h
    linarith [pow_le_pow_left₀ hl h 2, Nat.cast_nonneg (α := ℝ) m]
  let N := E ^ (1 / 3 : ℝ)
  have epos : 0 < E := by linarith
  have hp : 0 < N := by unfold N; positivity
  have cube : N ^ 3 = E := by
    unfold N
    rw [← Real.rpow_mul_natCast epos.le]
    norm_num
  suffices correction k < E by unfold E at this; linarith
  apply invert hp cube five
  · intro small
    by_contra! big
    exact big.not_gt (finite_bound (checks.finite E N five small hp cube)
      (geom.finite L E N p lo hu rfl five small hp cube big))
  · intro large
    by_contra! big
    exact big.not_gt (Large.bound checks.large hp (cube.trans_ge large)
      (geom.large L E N p lo hu rfl large hp cube big))

theorem area {k m : ℕ} (hk : 610 ≤ k) (hm : 1 ≤ m) (geom : Reduction k m)
    (checks : Checks) :
    min (((k : ℝ) + 1) ^ 2) ((k : ℝ) ^ 2 + m + correction k) ≤ minimumSide (k ^ 2 + m) ^ 2 := by
  obtain ⟨hl, ⟨p⟩⟩ := minimumSide_attained (k ^ 2 + m)
  rcases lt_or_ge (minimumSide (k ^ 2 + m)) ((k : ℝ) + 1) with hu | hu
  · exact min_le_of_right_le (strict hk hm geom checks p hl hu).le
  · exact min_le_of_left_le (pow_le_pow_left₀ (by positivity) hu 2)

/-- The first integer row at which the growing term improves on five. -/
theorem crossover (k : ℕ) : 5 < ((k : ℝ) / 14) ^ (3 / 8 : ℝ) ↔ 1024 ≤ k := by
  rw [← pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 8 ≠ 0),
      ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  rw [div_pow, lt_div_iff₀ (by norm_num)]
  norm_cast
  constructor
  · intro h
    by_contra! less
    have le := Nat.pow_le_pow_left (show k ≤ 1023 by omega) 3
    omega
  · intro h
    exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left h 3)

end SquarePacking.Finite.Growth
