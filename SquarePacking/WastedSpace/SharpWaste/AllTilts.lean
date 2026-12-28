module

public import SquarePacking.WastedSpace.SharpWaste.TiltBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All positive inclination thresholds on a square

Under a waste budget M L^(3/5), area alone covers the range below
the smallest scale in the fourfold-band argument.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace

/-- Uniform tail on the whole positive axis, with no lower cutoff on x. -/
theorem all_tiltTail_bound :
    ∃ C > (0 : ℝ), ∀ {L M : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → 1 ≤ M → P.waste ≤ M * L ^ (3 / 5 : ℝ) →
      ∀ {x : ℝ}, 0 < x → (P.tiltTail x : ℝ) * Real.sqrt x ^ 3 ≤ C * M ^ 2 * L ^ (6 / 5 : ℝ) := by
  obtain ⟨C, hc, tail⟩ := fine_tiltTail_bound
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro L M n P hl hm he x hx
  have lp : 0 < L := by linarith
  have mp : 0 < M := by linarith
  let R := M * L ^ (3 / 5 : ℝ)
  have hr : 0 < R := by unfold R; positivity
  have eq : R ^ 2 = M ^ 2 * L ^ (6 / 5 : ℝ) := by
    unfold R
    rw [mul_pow, ← Real.rpow_mul_natCast lp.le]
    norm_num
  rw [mul_assoc, ← eq]
  by_cases hs : 1 ≤ R * Real.sqrt x
  · have b := tail P lp.le he (Real.sqrt_pos.mpr hx) hs
    rw [Real.sq_sqrt hx.le] at b
    exact b.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
  have count : (P.tiltTail x : ℝ) ≤ L ^ 2 := by
    have h : P.tiltTail x ≤ n := by
      simpa [Packing.tiltTail] using
        Finset.card_filter_le Finset.univ (fun i => x ≤ (P.tile i).inclination)
    exact (Nat.cast_le.mpr h).trans (by simpa [sq] using P.card_le_area lp.le lp.le)
  have size : L ^ 2 ≤ R ^ 5 := by
    unfold R
    rw [mul_pow, ← Real.rpow_mul_natCast lp.le,
      show (3 / 5 : ℝ) * (5 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact (pow_le_pow_right₀ hl (by decide : 2 ≤ 3)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm))
  calc
    _ ≤ R ^ 5 * Real.sqrt x ^ 3 := mul_le_mul_of_nonneg_right (count.trans size) (by positivity)
    _ = (R * Real.sqrt x) ^ 3 * R ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((pow_le_one₀ (by positivity)
      (le_of_not_ge hs)).trans (le_max_left ..)) (sq_nonneg _)

end SquarePacking.WastedSpace
