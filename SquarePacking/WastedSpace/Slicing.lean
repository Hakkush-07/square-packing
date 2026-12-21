module

public import SquarePacking.WastedSpace.Slicing.Energy
public import SquarePacking.WastedSpace.Slicing.Detector

/-! # Explicit slicing estimates for arbitrary square packings

Only the two local geometric inputs to the six-direction argument use
the external checks in verification/external/planar/slicing.py.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.Slicing

open MeasureTheory Set Real
open scoped ENNReal

variable {n : ℕ} {L : ℝ}

/-- The two inequalities of the slicing appendix. -/
theorem appendix (checks : Checks) (hl : 0 ≤ L) (P : Packing (Fin n) L L) :
    √P.angularEnergy ≤ 20 * P.waste ∧
    L * integerDistance L ≤ P.waste + 400 / √3 * P.waste ^ 2 := by
  have a := angular checks hl P
  have w := P.waste_nonneg hl hl
  have b := (sqrt_le_iff.mp a).2
  have c : (3 : ℝ) / 4 * 17 ^ 2 ≤ 400 / √3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sqrt_nonneg 3,sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨by linarith, ?_⟩
  linarith only [board hl P, b, mul_le_mul_of_nonneg_right c (sq_nonneg P.waste)]

/-- The integer tile count improves any hypothetical violation to waste
at most 21/4. This proof is independent of the periodic scoring fields. -/
theorem large_half (checks : Checks) {k : ℕ} (hk : 12750 ≤ k)
    (P : Packing (Fin n) (k + 1 / 2 : ℝ) (k + 1 / 2 : ℝ)) : 25 / 4 ≤ P.waste := by
  by_contra! he
  have hk' : (12750 : ℝ) ≤ k := by exact_mod_cast hk
  have d : integerDistance ((k : ℝ) + 1 / 2) = 1 / 2 := by
    rw [integerDistance,abs_sub_round_eq_min,Int.fract_natCast_add,
      Int.fract_eq_self.mpr (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)]
    norm_num
  have q := (appendix checks (by positivity) P).2
  rw [d] at q
  have eq : P.waste = (k : ℝ) ^ 2 + k + 1 / 4 - n := by
    simp [Packing.waste]; ring
  have le : k ^ 2 + k ≤ n + 5 := by
    have t : (k : ℝ) ^ 2 + k < n + 6 := by linarith
    have : k ^ 2 + k < n + 6 := by exact_mod_cast t
    omega
  have r : (k : ℝ) ^ 2 + k ≤ n + 5 := by exact_mod_cast le
  have cap : P.waste ≤ 21 / 4 := by linarith
  have sq := pow_le_pow_left₀ (P.waste_nonneg (by positivity) (by positivity)) cap 2
  have c : 400 / √3 ≤ (231 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sqrt_nonneg 3,sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [hk',cap,q,sq,mul_le_mul_of_nonneg_right c (sq_nonneg P.waste)]

end SquarePacking.WastedSpace.Slicing
