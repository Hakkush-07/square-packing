module

public import SquarePacking.WastedSpace.BelowInteger.Moments
public import SquarePacking.WastedSpace.SharpWaste.MiddleScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flat columns at a shrinking shortfall

At side q x³⁰ the entering margin is still x¹⁵. The exceptional
width is O(q x²⁹), uniformly when 0 < q ≤ 1 and q x⁹ ≥ 1.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste

private theorem flat_width {A M C x q E V : ℝ} (ha : 0 < A) (hm : 1 ≤ M) (hc : 0 < C)
    (hx : 1 ≤ x) (pq : 0 < q) (sq : q ≤ 1) (big : 1 ≤ q * x ^ 9)
    (he : E ≤ M * q * x ^ 18) (hv : V ≤ C * (q ^ 2 * x ^ 44)) :
    A * E / (1 / x ^ 7) + 2 * x ^ 15 * (A * E) / x ^ 4 +
      V / (x ^ 15 / 4) + 2 * x ^ 15 ≤ (3 * A * M + 4 * C + 4) * q * x ^ 29 := by
  have hp := zero_lt_one.trans_le hx
  have pm := zero_lt_one.trans_le hm
  have e : E / q ≤ M * x ^ 18 := (div_le_iff₀ pq).mpr (by linarith only [he])
  have v : V / q ≤ C * x ^ 44 := (div_le_iff₀ pq).mpr (hv.trans
    (by rw [mul_assoc, mul_comm (x ^ 44)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_of_le_one pq.le sq (by decide))
            (by positivity)) hc.le))
  have b : 2 * x ^ 15 ≤ 2 * q * x ^ 29 := by
    have h := big.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx (by decide : 9 ≤ 14)) pq.le)
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * x ^ 15)]
  have u := middle_width ha hm hc hx e v
  calc
    _ ≤ q * (A * (E / q) / (1 / x ^ 7) + 2 * x ^ 15 * (A * (E / q)) / x ^ 4 +
          V / q / (x ^ 15 / 4) + 2 * x ^ 15) + 2 * x ^ 15 := by
        rw [mul_add q]
        have e' : 0 ≤ q * (2 * x ^ 15) := by positivity
        apply add_le_add_left
        apply le_add_of_le_of_nonneg _ e'
        exact le_of_eq (by field_simp)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left u pq.le,b]

theorem flat_columns {M α : ℝ} (hm : 1 ≤ M) (ha : 0 < α) :
    ∃ K > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ {q : ℝ}, 0 < q → q ≤ 1 → 1 ≤ q * x ^ 9 →
    ∀ {n : ℕ} (P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)), P.waste ≤ M * q * x ^ 18 →
      ∀ {δ : ℝ}, 1 / x ^ 7 ≤ δ / 2 → δ ≤ slopeCutoffAngle →
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (K * q * x ^ 29) ∧
        ∀ a ∈ Icc 0 (q * x ^ 30), a ∉ U → ∀ y ∈ Icc 0 (q * x ^ 30),
          verticalFlat P.pinwheelCompletion (1 / x ^ 12) α (a, y) := by
  obtain ⟨A,C,pa,pc,box⟩ := straight_boxes
  obtain ⟨D,pd,moment⟩ := tilt_moments hm
  obtain ⟨_,_,_,_,_,_,im⟩ := smoothed_moment_bound
  let T := 800 + 40000 * (1 + 2 * Real.pi * (C + 400))
  have pm := zero_lt_one.trans_le hm
  refine ⟨3 * A * M + 4 * D + 4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (202 : ℝ),eventually_ge_atTop (T / (α * 10 ^ 2))]
    with x big scale
  intro q pq sq enough n P he δ hh hs
  have hx : 1 ≤ x := by linarith
  have xp := zero_lt_one.trans_le hx
  have hl : 0 ≤ q * x ^ 30 := by positivity
  have hp : 0 < δ := by linarith [show 0 < 1 / x ^ 7 by positivity]
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  let w := fun p => ‖capField P.pinwheelCompletion δ p‖ + |capVelocity P.pinwheelCompletion δ p|
  have iw : Integrable w := (im P hl he (by positivity) hp hs').1
  have mass := (moment hx pq enough P he hp hs').1
  obtain ⟨U,mu,cost,good⟩ := box P hl hp hs iw (by positivity) (by positivity)
    (by positivity) (by positivity) hh (middle_room big)
  refine ⟨U,mu,cost.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · exact flat_width pa hm pd hx pq sq enough he mass
  intro a aa out y yy
  obtain ⟨b,bound⟩ := good a aa out y yy
  refine ⟨b,(mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans ((middle_error pc hx).trans ?_)⟩
  exact (div_le_iff₀ xp).mpr
    (((div_le_iff₀ (by positivity : 0 < α * 10 ^ 2)).mp scale).trans_eq (mul_comm ..))

end SquarePacking.WastedSpace.BelowInteger
