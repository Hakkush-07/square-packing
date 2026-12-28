module

public import SquarePacking.WastedSpace.BelowInteger.Rescale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The half-integer energy test after division by the shortfall
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

/-- After dividing by q, the required energy is one. Apply the original
half-integer span test to the divided costs. -/
theorem relative_energy {x ε s B T η σ Z k C U V M q : ℝ}
    (a : Accuracy x ε s B T η σ (Z + 6) k C U V M)
    (pq : 0 < q) (hx : 1 ≤ x) (room : 1 ≤ q * x ^ 9)
    {A δ ξ waste r : ℝ} {peak mass jump : ℝ≥0∞}
    (eq : q = 2 * (1 - r))
    (ha : A ∈ Icc ε (2 * M + 2 * ε)) (cut : δ ≤ 1 / x) (fee : ξ ≤ s)
    (nw : 0 ≤ waste) (low : waste ≤ M * q * x ^ 18)
    (bill : (peak + mass) / ENNReal.ofReal (q * x ^ 18) ≤ ENNReal.ofReal (2 * M + ε))
    (energy : ENNReal.ofReal (s * x ^ 12) * ENNReal.ofReal (2 * (1 - r) - 5 * (σ * q)) ≤
      pathBudget x (s * x ^ 12) (s * A) (distance A) s B (s ^ 2) η (σ * q) ξ waste V peak jump)
    (back : 2 * jump ≤
      jumpBudget x (s * x ^ 12) B T η (σ * q) (Z * q) k δ C (U * q) s waste mass) :
    SpanTest (1 / 2) ε A (q * x ^ 18) (peak + mass) := by
  have ne := (ENNReal.ofReal_pos.mpr pq).ne'
  have cancel (z : ℝ≥0∞) := @ENNReal.mul_div_cancel _ z ne ENNReal.ofReal_ne_top
  have same : (peak / ENNReal.ofReal q + mass / ENNReal.ofReal q) / ENNReal.ofReal (x ^ 18) =
      (peak + mass) / ENNReal.ofReal (q * x ^ 18) := by
    rw [ENNReal.div_add_div_same,ENNReal.ofReal_mul pq.le,
      ← ENNReal.mul_div_mul_left _ _ ne ENNReal.ofReal_ne_top,cancel]
  rw [← same] at bill
  have bound : waste / q ≤ M * x ^ 18 := (div_le_iff₀ pq).mpr (by linarith only [low])
  have test := finite_energy a (r := 1 / 2) (jump := jump / ENNReal.ofReal q)
    ha cut fee (div_nonneg nw pq.le) bound bill
  suffices h : SpanTest (1 / 2) ε A (x ^ 18) (peak / ENNReal.ofReal q + mass / ENNReal.ofReal q) by
    unfold SpanTest normalized at h ⊢
    rwa [same] at h
  apply test
  · apply (ENNReal.mul_le_mul_iff_right ne ENNReal.ofReal_ne_top).mp
    rw [← path_budget_mul pq,cancel,cancel,mul_div_cancel₀ _ pq.ne',
      mul_left_comm,← ENNReal.ofReal_mul pq.le,
      show q * (2 * (1 - 1 / 2) - 5 * σ) = 2 * (1 - r) - 5 * (σ * q) by
        linarith only [eq]]
    exact energy
  apply (ENNReal.mul_le_mul_iff_right ne ENNReal.ofReal_ne_top).mp
  apply le_trans _ (jump_budget_mul pq hx room a.stage ..)
  rw [mul_left_comm,cancel,cancel,mul_div_cancel₀ _ pq.ne']
  exact back

end SquarePacking.WastedSpace.BelowInteger
