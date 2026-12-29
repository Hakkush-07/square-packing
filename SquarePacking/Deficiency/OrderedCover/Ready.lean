module

public import SquarePacking.Deficiency.OrderedCover.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fitting the array in the strip and bounding the final test loss -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open Filter

/-- Uniform in the test and the choice of a division. -/
def loss (D : ℝ) (k : ℕ) (B K : ℝ) :=
  D * (B * power (-1) k + K * power (-60) k)

namespace Parameters

variable (P : Parameters)

structure Ready (k : ℕ) : Prop where
  large : 4 ≤ height k
  scale : 48 * P.s k ≤ 1
  short : 16 * (k + 10 : ℝ) * P.e k ^ 2 ≤ 1
  small : 128 * (k + 10 : ℝ) * P.e k ≤ (height k : ℝ) ^ 2
  width : 42 * P.W k ≤ 1
  room : 3 + 2 * P.T k + 6 * P.W k ≤ 3 * height k
  tilt : (P.totals k).tilt ≤ power (-48) k

theorem ready : ∀ᶠ k in atTop, P.Ready k := by
  have side := Rate.side.add ((Rate.const 10).relax 96 (by decide))
  have space := (((Rate.const 3).relax 18 (by decide)).add (P.T_order.scale 2)).add
    ((P.W_order.scale 6).relax 18 (by decide))
  filter_upwards [height_large, (P.s_order.scale 48).vanishes (by decide) zero_lt_one,
    ((side.scale 16).mul P.e_order.sq).vanishes (by decide) zero_lt_one,
    ((side.scale 128).mul P.e_order).small 40 (by decide) zero_lt_one,
    (P.W_order.scale 42).vanishes (by decide) zero_lt_one,
    space.small 20 (by decide) (by norm_num : (0 : ℝ) < 3),
    P.tilt_order.small (-48) (by decide) zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with k large scale short small width room tilt hk
  rw [one_mul] at small tilt
  have high : power 20 k ≤ height k := Nat.le_ceil _
  refine ⟨large, scale, short, small.trans ?_, width, room.trans ?_, tilt⟩
  · rw [show power 40 k = power 20 k ^ 2 by rw [pow_two]; exact power_add 20 20 hk]
    exact pow_le_pow_left₀ (power_pos _ hk).le high 2
  exact mul_le_mul_of_nonneg_left high (by norm_num)

theorem loss_bound :
    ∃ D > (0 : ℝ), ∀ᶠ k in atTop, ∀ {B K : ℝ}, 0 ≤ B → 0 ≤ K →
      B * P.error k + K * (P.totals k).lipschitz ≤ loss D k B K := by
  obtain ⟨a, pa, ba⟩ := P.error_order.bound
  obtain ⟨b, pb, bb⟩ := P.slope_order.bound
  refine ⟨a + b, add_pos pa pb, ?_⟩
  filter_upwards [ba, bb, eventually_gt_atTop (0 : ℕ)] with k ea eb hk
  intro B K nb nk
  have x := ((le_abs_self _).trans ea).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right pb.le) (power_pos _ hk).le)
  have y := ((le_abs_self _).trans eb).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left pa.le) (power_pos _ hk).le)
  exact (add_le_add (mul_le_mul_of_nonneg_left x nb)
    (mul_le_mul_of_nonneg_left y nk)).trans_eq (by unfold loss; ring)

end Parameters

end SquarePacking.Deficiency.OrderedCover
