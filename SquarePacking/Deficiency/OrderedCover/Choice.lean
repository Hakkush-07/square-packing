module

public import SquarePacking.Deficiency.OrderedCover.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Verifying the price and compression conditions

The peak is chosen at equality for the announced waste bound. The
absorption and price constraints then determine κ and γ. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open Filter

def allowance (c : ℝ) (k : ℕ) := c * power 36 k

theorem allowance_eq (c : ℝ) (k : ℕ) : allowance c k = c * (k : ℝ) ^ (3 / 8 : ℝ) := by
  norm_num [allowance, power]

namespace Parameters

variable (P : Parameters) {k : ℕ}

theorem e_pos (hk : 0 < k) : 0 < P.e k := mul_pos P.pm (power_pos _ hk)

theorem s_nn (hk : 0 < k) : 0 ≤ P.s k :=
  mul_nonneg (zero_le_one.trans P.pc) (mul_nonneg (Nat.cast_nonneg _) (P.e_pos hk).le)

theorem κ_nn (hk : 0 < k) : 0 ≤ P.κ k := by
  have := P.s_nn hk
  have := power_pos 79 hk
  unfold κ
  positivity

theorem γ_nn (hk : 0 < k) : 0 ≤ P.γ k := by
  have ps := P.s_nn hk
  have pa := P.pa
  have pe := P.e_pos hk
  have pq : 0 ≤ P.Q k := by unfold Q; positivity
  have pt : 0 ≤ P.T k := Real.sqrt_nonneg _
  have pv : 0 ≤ P.V k := by unfold V; positivity
  have pj : 0 ≤ P.J k := by unfold J; positivity
  have pz := power_pos (-120) hk
  have pw : 0 ≤ P.W k := by unfold W; positivity
  have pp := P.pp
  have pn := P.κ_nn hk
  have ph := power_pos (-20) hk
  have pr := power_pos (-79) hk
  have pl := power_pos 60 hk
  simp only [γ, Totals.price, Totals.excess, Totals.changes, Totals.squares,
    Totals.sqErr, Totals.sumErr, Totals.tilt, totals]
  positivity

theorem peak {c c₀ : ℝ} (pc : 0 < c) (rel : P.p₀ * c ^ (5 / 3 : ℝ) = c₀) (hk : 0 < k) :
    P.p k * allowance c k ^ (5 / 3 : ℝ) = c₀ := by
  have eq : power 36 k ^ (5 / 3 : ℝ) = power 60 k := by
    unfold power
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [allowance, Real.mul_rpow pc.le (power_pos _ hk).le, eq, p, mul_mul_mul_comm,
    mul_comm (power (-60) k), power_cancel 60 hk, mul_one, rel]

theorem pay (hk : 0 < k) :
    P.γ k * P.p k = (P.totals k).price k (P.κ k) (power (-79) k) := by
  rw [γ, p, mul_assoc, mul_mul_mul_comm _ (power 60 k), power_cancel 60 hk, mul_one,
    mul_comm _ P.p₀, ← mul_assoc, one_div, inv_mul_cancel₀ P.pp.ne', one_mul]

theorem conditions {c c₀ : ℝ} (pc : 0 < c) (rel : P.p₀ * c ^ (5 / 3 : ℝ) = c₀) :
    ∀ᶠ k in atTop, Conditions (P.totals k) k (height k) (allowance c k) c₀
      (P.p k) (power (-79) k) (P.κ k) (P.γ k) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    P.cost_order.small 20 (by decide) (by norm_num : (0 : ℝ) < 1 / 8),
    (Rate.base (-79)).small (-60) (by decide) P.pp,
    P.κ_order.vanishes (by decide) (by norm_num : (0 : ℝ) < 1 / 2)] with k hk cost clip half
  refine ⟨height_weight hk, cost.trans ?_, (power_pos _ hk).le, clip, mul_pos P.pp (power_pos _ hk),
    (P.peak pc rel hk).le, P.κ_nn hk, half, ?_, P.γ_nn hk, (P.pay hk).ge⟩
  · unfold height
    linarith only [Nat.le_ceil (power 20 k)]
  rw [κ, mul_assoc, power_cancel 79 hk, mul_one]
  exact le_rfl

end Parameters

end SquarePacking.Deficiency.OrderedCover
