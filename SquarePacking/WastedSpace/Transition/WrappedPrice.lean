module

public import SquarePacking.WastedSpace.Transition.LineMasks
public import SquarePacking.WastedSpace.SharpWaste.Spans.SelectLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Allowing for the unwrapped fraction in the price of a section -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Filter
open Charging Joint

/-- Apply the old section estimate on a population of mass p. Only the
threshold and the tolerances on missing labels need rescaling. -/
theorem price_for_fraction {M ε p b w x q ξ D Z V H : ℝ} (pm : 0 < M) (pe : 0 < ε)
    (pp : 0 < p) (up : p ≤ 1) (px : 0 < x) (nb : 0 ≤ b) (bill : b / x ^ 18 ≤ 2 * M + ε)
    (waste : w ≤ M * x ^ 18) (nf : 0 ≤ ξ) (nd : 0 ≤ D)
    (fee : 2 * ξ * D * M ≤ ε / 8) (wide : (M + ε) / p < x ^ 5)
    (eq : q = SharpWaste.Spans.fraction M ε) (miss : Z / p ≤ q * x ^ 30)
    (err : V / p / H ≤ q * x ^ 30) :
    let a := (b / x ^ 18 / p / 2 + ε / p / 2) / x ^ 12
    0 < a ∧ a < 1 / x ^ 7 ∧
      (1 - p + p * q) * x ^ 30 + Z + ((b / 2 + 2 * ξ * (D * w)) / a + V / H) <
        x ^ 30 := by
  intro a
  have big : M + ε < x ^ 5 * p := (div_lt_iff₀ pp).mp wide
  obtain ⟨_,_,room⟩ := price_room pm pe px nb bill waste nf nd fee
    (big.trans_le (mul_le_of_le_one_right (by positivity) up)) eq miss err
  have pa : 0 < a := by unfold a; positivity
  refine ⟨pa,?_,?_⟩
  · unfold a
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    field_simp
    have cost := (div_le_iff₀ (by positivity : 0 < x ^ 18)).mp bill
    linarith only [cost,mul_lt_mul_of_pos_right big (show 0 < x ^ 18 by positivity)]
  have identity : a = ((b / x ^ 18 / 2 + ε / 2) / x ^ 12) / p := by
    unfold a
    ring
  rw [identity, div_div_eq_mul_div]
  have c := mul_lt_mul_of_pos_left room pp
  rw [mul_add, mul_add, mul_div_cancel₀ _ pp.ne', mul_add,
    ← mul_div_assoc p (V / p) H, mul_div_cancel₀ _ pp.ne', ← mul_div_assoc,
    mul_comm p (b / 2 + _)] at c
  linarith only [c]

end SquarePacking.WastedSpace.Transition
