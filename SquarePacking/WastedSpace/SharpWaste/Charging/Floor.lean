module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Staggered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The endpoint floor pays for all used slabs

The reference scale b is the window budget and ξ b is the
threshold in integrated units. We need no bound on the number
of slabs on which the transformed profile is constant.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

def cut (c x : ℝ) : ℝ := max (x - c) 0

theorem cut_mono (c : ℝ) : Monotone (cut c) :=
  fun _ _ h => max_le_max (by linarith) le_rfl

theorem cut_lipschitz (c x y : ℝ) : |cut c x - cut c y| ≤ |x - y| :=
  (abs_max_sub_max_le_abs ..).trans_eq (by rw [sub_sub_sub_cancel_right])

theorem mul_cut {m : ℝ} (pm : 0 < m) (c x : ℝ) :
    m * cut (c / m) x = cut c (m * x) := by
  rw [cut, cut, mul_max_of_nonneg _ _ pm.le, mul_zero, mul_sub, mul_div_cancel₀ _ pm.ne']

/-- X and Y are the two endpoint values of ml times the absolute
slope discrepancy. The endpoint and contact errors may be different. -/
structure SlabEstimate (ρ c X Y F δ ε : ℝ) : Prop where
  pos : 0 ≤ ρ
  area : 0 ≤ F
  approx : ∃ p q u v L R : ℝ, ρ ≤ p ∧ ρ ≤ q ∧ p + q = 1 ∧
    ContactEstimate p q u v L R F ε ∧ |X - abs u| ≤ δ ∧ |Y - abs v| ≤ δ

variable {ρ c X Y F δ ε : ℝ}

theorem SlabEstimate.endpoints (h : SlabEstimate ρ c X Y F δ ε) :
    |cut c Y - cut c X| ≤ 2 * F + (4 * ε + 2 * δ) ∧
    ρ * max X Y ≤ 2 * F + (4 * ε + 2 * δ) := by
  obtain ⟨p, q, u, v, L, R, hp, hq, one, contact, x, y⟩ := h.approx
  obtain ⟨a, b⟩ := max_le_iff.mp (contact_bound contact hp hq h.pos one)
  obtain ⟨xl, xu⟩ := abs_le.mp x
  obtain ⟨yl, yu⟩ := abs_le.mp y
  constructor
  · apply (cut_lipschitz c Y X).trans
    exact abs_le.mpr ⟨by linarith [(abs_le.mp a).1], by linarith [(abs_le.mp a).2]⟩
  have d : 0 ≤ δ := (abs_nonneg _).trans x
  have high : max X Y ≤ |u| + |v| + δ :=
    max_le (by linarith [abs_nonneg v]) (by linarith [abs_nonneg u])
  linarith only [b, mul_le_mul_of_nonneg_left high h.pos, d,
    mul_le_of_le_one_left d (by linarith : ρ ≤ 1)]

theorem SlabEstimate.active (h : SlabEstimate ρ c X Y F δ ε)
    (small : 4 * ε + 2 * δ ≤ ρ * c / 2) (used : cut c Y ≠ cut c X) : ρ * c / 4 ≤ F := by
  have cross : c ≤ max X Y := by
    by_contra! bad
    obtain ⟨hx, hy⟩ := max_lt_iff.mp bad
    exact used (by rw [cut, cut, max_eq_right (sub_nonpos.mpr hy.le),
      max_eq_right (sub_nonpos.mpr hx.le)])
  linarith only [mul_le_mul_of_nonneg_left cross h.pos, h.endpoints.2, small]

/-- If the error is at most κ/4 times the floor times the
minimum overlap, the loss in the sharp coefficient is at most κ.
This works with arbitrarily many inactive slabs, even for F = 0. -/
theorem SlabEstimate.charge (h : SlabEstimate ρ c X Y F δ ε) {κ : ℝ}
    (hc : 0 ≤ c) (nk : 0 ≤ κ) (sk : κ ≤ 2)
    (small : 4 * ε + 2 * δ ≤ κ * (ρ * c / 4)) :
    |cut c Y - cut c X| ≤ (2 + κ) * F := by
  rcases eq_or_ne (cut c Y) (cut c X) with eq | used
  · rw [eq, sub_self, abs_zero]
    exact mul_nonneg (by positivity) h.area
  have low : 4 * ε + 2 * δ ≤ ρ * c / 2 := by
    linarith only [small, mul_le_mul_of_nonneg_right sk (mul_nonneg h.pos hc)]
  linarith only [small, h.endpoints.1, mul_le_mul_of_nonneg_left (h.active low used) nk]

end SquarePacking.WastedSpace.SharpWaste.Charging
