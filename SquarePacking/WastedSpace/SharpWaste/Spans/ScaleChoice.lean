module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Survive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common scales for the two families

Take L = x^30, use x² for both widths and allow any angular cap from
x⁻² to x⁻¹. The trace accuracy is fixed after the slab tolerances.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Filter

variable {K J A ρ γ ξ δ δ₀ h D C N k M α x : ℝ}

theorem price_choice (hk : 0 < K) (hj : 0 < J) (ha : 0 < A)
    (ρ γ k N : ℝ) :
    ∃ D > (0 : ℝ), launchPrice K J A ρ γ ≤ D ∧
      ShortPrice K J A ρ D (3 * (k + 1)) N ∧ 3 * k ≤ D := by
  let H := 3 * (k + 1)
  obtain ⟨D,hd⟩ := exists_gt (max 0 (max (launchPrice K J A ρ γ) (max N
    (max (2 * H + K * N) (max (2 * H + J * N) (max (2 * H + A * N)
      (max (rowError (2 * H + K * N) ρ) (3 * k))))))))
  simp only [max_lt_iff] at hd
  obtain ⟨pos,price,cost,u,v,w,r,t⟩ := hd
  refine ⟨D,pos,price.le,⟨cost.le,?_,r.le⟩,t.le⟩
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨hk.le,u.le⟩
  · exact ⟨hj.le,v.le⟩
  exact ⟨ha.le,w.le⟩

structure ShortScale (U e β C N γ h k M α δ : ℝ) : Prop where
  width : 10 ≤ γ * (U / 2)
  slow : 3 ≤ h * (γ * (U / 2))
  small : e ≤ γ / 2
  cost : C * N * e ≤ γ / 2
  speed : (1 + γ) * (3 * U) * (k * e) ≤ 1 / 8
  relative : e * U ≤ h * δ
  short : 3 * U ≤ 1 / e
  fit : 3 * U + U + β ≤ M / e
  cap : (k + α) * e ≤ δ / 2
  tilt : (k + α) ^ 2 * e ≤ α

theorem short_scale (pg : 0 < γ) (ph : 0 < h) (pm : 10 ≤ M)
    (pa : 0 < α) (C N k : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ δ : ℝ, 1 / x ^ 2 ≤ δ →
      ShortScale (x ^ 2) (1 / x ^ 6) (1 / x ^ 3) C N γ h k M α δ := by
  have pow (j : ℕ) (hj : j ≠ 0) (b : ℝ) : ∀ᶠ x : ℝ in atTop, b ≤ x ^ j :=
    (tendsto_pow_atTop hj).eventually (eventually_ge_atTop b)
  filter_upwards [eventually_ge_atTop (2 : ℝ),pow 2 (by decide) (20 / γ),
    pow 2 (by decide) (6 / (h * γ)),pow 6 (by decide) (2 / γ),
    pow 6 (by decide) (2 * C * N / γ),pow 4 (by decide) (24 * (1 + γ) * k),
    pow 2 (by decide) (1 / h),pow 4 (by decide) (2 * (k + α)),
    pow 6 (by decide) ((k + α) ^ 2 / α)] with x two w slow small cost fast rel cap tilt
  intro δ lo
  have px : 0 < x := by linarith
  have large := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two 4
  have grow : 10 * x ^ 2 ≤ x ^ 6 := by
    rw [show x ^ 6 = x ^ 4 * x ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  constructor
  · linarith only [(div_le_iff₀ pg).mp w]
  · linarith only [(div_le_iff₀ (mul_pos ph pg)).mp slow]
  · field_simp
    linarith only [(div_le_iff₀ pg).mp small]
  · field_simp
    linarith only [(div_le_iff₀ pg).mp cost]
  · field_simp
    linarith only [fast]
  · apply le_trans _ (mul_le_mul_of_nonneg_left lo ph.le)
    field_simp
    linarith only [(div_le_iff₀ ph).mp rel]
  · rw [one_div,one_div,inv_inv]
    linarith [sq_nonneg x]
  · rw [one_div (x ^ 6),div_inv_eq_mul]
    have le : 1 / x ^ 3 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith))
    linarith only [le,grow,mul_le_mul_of_nonneg_right pm (by positivity : 0 ≤ x ^ 6),
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two 2]
  · apply le_trans _ (div_le_div_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 2))
    field_simp
    linarith only [cap]
  field_simp
  linarith only [(div_le_iff₀ pa).mp tilt]

end SquarePacking.WastedSpace.SharpWaste.Spans
