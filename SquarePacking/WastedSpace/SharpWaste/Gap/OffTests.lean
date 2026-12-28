module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GapDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Selecting the extra off-mask test within the history mesh allowance -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

private theorem off_area {x a C M W : ℝ} (hx : 1 ≤ x) (pa : 0 < a) (pc : 0 < C)
    (nm : 0 ≤ M) (waste : W ≤ M * x ^ 18) :
    bitCost C (4 * (4 * a / x ^ 12)) W ≤
      (2 * M + (diskArea 10).toReal * M * C / (4 * a)) * x ^ 30 := by
  have px := zero_lt_one.trans_le hx
  unfold bitCost
  rw [add_mul]
  apply add_le_add
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (waste.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 18 ≤ 30)) nm)) zero_le_two
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left waste ENNReal.toReal_nonneg) (by positivity)).trans_eq
  field_simp

/-- The extra section test costs O(x^18) in line measure for fixed τ.
It fits in the spare quarter of the allowance in HistoryAvailable. -/
theorem off_tests {a W E τ η : ℝ} (pa : 0 < a) (nw : 0 ≤ W)
    (pt : 0 < τ) (pn : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z y β : ℝ}
        {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
        {cost : ℝ → ℝ},
      0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → PhaseAngles P δ (4 * a / x ^ 12) β →
      P.waste ≤ W * x ^ 18 →
      EntryBudget P.pinwheelCompletion δ .horizontal (f false).flow r cost →
      ContDiff ℝ 1 (TransportDirection.horizontal.sectionVelocity
        (capVelocity P.pinwheelCompletion δ)) →
      y ∈ Icc s r → Icc 0 L ⊆ Icc s r → (∫ z, cost z) ≤ E * x ^ 18 →
      ∃ Q, OffSlope P δ (4 * a / x ^ 12) |β| Q ∧
        OffLines (η * x ^ 24 / 4) (AvoidsArea (f false).flow L y (τ * x ^ 12) Q) := by
  obtain ⟨C,pc,use⟩ := off_slope
  let A' := 2 * W + (diskArea 10).toReal * W * C / (4 * a)
  have na : 0 ≤ A' := by unfold A'; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4 * (7 * E + 3 * A' / τ) / η)] with x hx big
  have px := zero_lt_one.trans_le hx
  intro n L s r δ M α N k K J A ρ ξ D h γ Z y β P f cost hl hp hs shape waste budget cv hy room mass
  obtain ⟨Q,mq,cq,ok⟩ := use hl hp hs shape
  have price : volume Q ≤ ENNReal.ofReal (A' * x ^ 30) :=
    cq.trans (ENNReal.ofReal_le_ofReal (off_area hx pa pc nw waste))
  obtain ⟨U,mu,cu,get⟩ := area_tests (f := f) (j := false) budget cv hy room mass mq
    (by positivity) price (mul_pos pt (pow_pos px 12))
  refine ⟨Q,ok,U,mu,cu.trans (ENNReal.ofReal_le_ofReal ?_),get⟩
  have h := (div_le_iff₀ pn).mp (big.trans (le_self_pow₀ hx (by decide : 6 ≠ 0)))
  rw [show 3 * (A' * x ^ 30) / (τ * x ^ 12) = 3 * A' / τ * x ^ 18 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg px.le 18)]

end SquarePacking.WastedSpace.SharpWaste.Gap
