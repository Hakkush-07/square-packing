module

public import SquarePacking.WastedSpace.SharpWaste.Spans.CappedSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for the upper tilt cutoff on a board of side q x³⁰

The base charge and the allowed height error both scale by q. The
integrated comparison cost must therefore be controlled on the q² scale.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

theorem relative_price {M ε b w x q ξ D Z V τ : ℝ} (pm : 0 < M) (pe : 0 < ε)
    (px : 0 < x) (pq : 0 < q) (nb : 0 ≤ b) (bill : b / (q * x ^ 18) ≤ 2 * M + ε)
    (waste : w ≤ M * q * x ^ 18) (nf : 0 ≤ ξ) (nd : 0 ≤ D)
    (fee : 2 * ξ * D * M ≤ ε / 8) (wide : M + ε < x ^ 5)
    (miss : Z * x ^ 23 ≤ fraction M ε * x ^ 30)
    (excess : V ≤ fraction M ε * x ^ 30 * (τ * x ^ 12) * q ^ 2) (pt : 0 < τ) :
    let a := (b / (q * x ^ 18) / 2 + ε / 2) / x ^ 12
    0 < a ∧ a < 1 / x ^ 7 ∧
      fraction M ε * (q * x ^ 30) + Z * q * x ^ 23 +
        ((b / 2 + 2 * ξ * (D * w)) / a + V / (τ * q * x ^ 12)) < q * x ^ 30 := by
  have eq : b / q / x ^ 18 = b / (q * x ^ 18) := by field_simp
  have h := price_room (b := b / q) (w := w / q) (V := V / q ^ 2) (H := τ * x ^ 12)
    pm pe px (by positivity) (by rwa [eq])
    ((div_le_iff₀ pq).mpr (by linarith only [waste])) nf nd fee wide rfl miss
    ((div_le_iff₀ (by positivity)).mpr ((div_le_iff₀ (by positivity)).mpr excess))
  dsimp only at h
  rw [eq] at h
  intro a
  obtain ⟨pa,small,room⟩ := h
  refine ⟨pa,small,?_⟩
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left room pq)
  change _ = q * (_ + _ + ((_ + _) / a + _))
  field_simp

theorem relative_price_scale {M ε C V τ : ℝ} (pm : 0 < M) (pe : 0 < ε)
    (pc : 0 < C) (pv : 0 < V) (pt : 0 < τ) (Z : ℝ) :
    ∀ᶠ x : ℝ in atTop, M + ε < x ^ 5 ∧ Z * x ^ 23 ≤ fraction M ε * x ^ 30 ∧
    ∀ {q : ℝ}, 0 < q → 1 ≤ q * x ^ 9 → ∀ w ∈ Icc 0 (M * q * x ^ 18),
      (2 * x ^ 2 + 2) * C * ((diskArea 200).toReal * w) + V * w ^ 2 ≤
        fraction M ε * x ^ 30 * (τ * x ^ 12) * q ^ 2 := by
  let D := (diskArea 200).toReal
  have nd : 0 ≤ D := ENNReal.toReal_nonneg
  have pf := (section_fraction pm pe).1
  filter_upwards [price_scale pm pe pc pv pt Z,eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).eventually
      (eventually_ge_atTop ((4 * C * D * M + V * M ^ 2) / (fraction M ε * τ)))]
    with x old hx large
  refine ⟨old.1,old.2.1,?_⟩
  intro q pq big w hw
  have px := zero_lt_one.trans_le hx
  have width : q * x ^ 20 ≤ q ^ 2 * x ^ 36 := by
    have h := big.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx (by decide : 9 ≤ 16)) pq.le)
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ q * x ^ 20)]
  have first : (2 * x ^ 2 + 2) * C * (D * w) ≤ 4 * C * D * M * (q ^ 2 * x ^ 36) := by
    calc
      _ ≤ 4 * x ^ 2 * C * (D * (M * q * x ^ 18)) := by
        have := hw.1
        gcongr
        · linarith [one_le_pow₀ hx (n := 2)]
        exact hw.2
      _ = 4 * C * D * M * (q * x ^ 20) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left width (by positivity)
  have second := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 hw.2 2) pv.le
  change (_ * C * (D * w) + _) ≤ _
  linarith only [first,second,mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (mul_pos pf pt)).mp large) (by positivity : 0 ≤ q ^ 2 * x ^ 36)]

end SquarePacking.WastedSpace.BelowInteger
