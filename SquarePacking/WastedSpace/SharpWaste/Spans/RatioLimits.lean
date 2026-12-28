module

public import SquarePacking.WastedSpace.SharpWaste.Spans.DirectionRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Room for the two straight shifts

Any fixed bounds on the base cost and on normalized waste suffice.
On the scale of the board the phase error is at most x⁻².
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter

theorem ratio_limits {q K A η : ℝ} (pq : 0 < q) (pa : 0 < A) (ph : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ {δ : ℝ}, 1 / x ^ 2 ≤ δ →
      K * x ^ 29 ≤ q * x ^ 30 ∧ 1 / x ^ 7 ≤ δ / 2 ∧
      (A + η / 4) * (1 / x ^ 12) ≤ δ / 2 ∧
      1 / x ^ 3 + 2 * Real.pi * A ^ 2 * (1 / x ^ 12) ≤ 1 / x ^ 2 := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),eventually_ge_atTop (K / q),
    eventually_ge_atTop (2 * (A + η / 4)),eventually_ge_atTop (4 * Real.pi * A ^ 2)]
    with x big size left right
  intro δ lo
  have one : 1 ≤ x := by linarith
  have px := zero_lt_one.trans_le one
  have sq : x ≤ x ^ 10 := le_self_pow₀ one (by decide)
  have fifth : x ≤ x ^ 5 := le_self_pow₀ one (by decide)
  have cut := div_le_div_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨?_,le_trans ?_ cut,le_trans ?_ cut,?_⟩
  · rw [show q * x ^ 30 = (x * q) * x ^ 29 by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pq).mp size) (by positivity)
  · field_simp
    linarith
  · field_simp
    linarith
  · have a : 1 / x ^ 3 ≤ 1 / x ^ 2 / 2 := by field_simp; linarith
    have b : 2 * Real.pi * A ^ 2 * (1 / x ^ 12) ≤ 1 / x ^ 2 / 2 := by
      field_simp
      linarith
    linarith

theorem phase_sections {q M A η : ℝ}
    (pq : 0 < q) (hm : 1 ≤ M) (pa : 0 < A) (ph : 0 < η) (sh : η ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) (x ^ 30) (x ^ 30)),
      P.waste ≤ M * x ^ 18 → ∀ {δ h : ℝ}, 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle →
      |h| ≤ x ^ 12 → ∀ d : TransportDirection,
      ∃ U : Set ℝ, volume U ≤ ENNReal.ofReal (q * x ^ 30) ∧
      ∀ y ∈ Icc 0 (x ^ 30), y ∉ U →
        ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (x ^ 21) ∧
        ∀ t ∈ Icc 0 (x ^ 30), t ∉ V → magnitude P.pinwheelCompletion δ d (y,t) ∈
          Icc (η / x ^ 12) (A / x ^ 12) → ∀ s ∈ ({h, -h} : Set ℝ),
          crossError P.pinwheelCompletion δ d y t s ≤ 1 / x ^ 2 := by
  obtain ⟨K,X,_,large,ratio⟩ := direction_ratio hm (by positivity : 0 < η / 4) (by linarith)
  filter_upwards [eventually_ge_atTop X,ratio_limits (K := K) pq pa ph] with x hx cut
  have px := zero_lt_one.trans_le (large.trans hx)
  intro n P waste δ h lo cap step d
  obtain ⟨len,low,hi,error⟩ := cut lo
  obtain ⟨U,_,cu,ok⟩ := ratio hx P waste low cap step d
  refine ⟨U,cu.trans (ENNReal.ofReal_le_ofReal len),?_⟩
  intro y hy uy
  obtain ⟨V,mv,cv,good⟩ := ok y hy uy
  refine ⟨V,mv,cv,?_⟩
  intro t ht out band s hs
  apply le_trans (good t ht out hi _ s hs) error
  rw [← div_eq_mul_one_div,← div_eq_mul_one_div]
  exact ⟨(div_le_div_of_nonneg_right (by linarith : 3 * (η / 4) ≤ η)
    (by positivity)).trans band.1,band.2⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
