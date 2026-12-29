module

public import SquarePacking.Deficiency.StripCover.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordered arc budget from the local bounds on the tile array -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered

namespace Layout

variable {k N : ℕ} (D : Layout k N) (W : Window N) {H : ℝ}

/-- An upper bound on the sum of squared column means, available
before the choice of the ordered split. -/
def squares := ∑ i ∈ Finset.range k, (|D.F.b (i + 1)| + D.err W i) ^ 2

def changes := ∑ i ∈ Finset.range k, (6 * D.F.ε (i + 1) + D.err W i)

def excess (H κ : ℝ) :=
  (κ * D.squares W + (∑ i ∈ Finset.range k, D.err W i * (2 * (H * D.B) + D.err W i)) +
    224 * (H * D.B) * (∑ i ∈ Finset.range (k + 1), D.F.ε i)) / (1 - κ)

theorem energy_bound : energy (D.arc W) k ≤ D.squares W := by
  rw [energy, Nat.Ico_zero_eq_range]
  refine Finset.sum_le_sum fun i hi => ?_
  have ik := Finset.mem_range.mp hi
  have diff := (abs_sub_abs_le_abs_sub _ _).trans (D.near_mean W ik)
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  unfold err
  linarith only [diff, (abs_nonneg _).trans (D.near i ik 0 (Nat.zero_le _))]

theorem trim_bound (wh : ∀ x, W.weight x ≤ H) :
    (D.scan W wh).trimming ≤ 56 * (H * D.B) * (∑ i ∈ Finset.range (k + 1), D.F.ε i) := by
  have nh := (W.positive 0).trans (wh _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have ik := Finset.mem_range.mp hi
  have slopes := add_le_add (D.slopes_le i ik.le) (D.slopes_le (i + 1) ik)
  have pos := (D.F.step i).pos
  have h := mul_le_mul_of_nonneg_left slopes (show 0 ≤ 4 * (D.F.step i).trim by positivity)
  have b := mul_le_mul_of_nonneg_right (D.F.step i).cost D.nn
  change H * (4 * (D.F.step i).trim * ((D.stack i).slopes N + (D.stack (i + 1)).slopes N)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h nh, mul_le_mul_of_nonneg_left b nh]

/-- Price estimate (O4) with a loss given explicitly by the tile data. -/
theorem price (wh : ∀ x, W.weight x ≤ H) {t κ : ℝ}
    (nt : 0 ≤ t) (nk : 0 ≤ κ) (sk : κ < 1) (budget : 6 * (W.rate * D.B) ≤ κ * t) :
    totalPrice (D.arc W) t k ≤ energy (D.arc W) k + D.excess W H κ := by
  have cost := (D.scan W wh).price_bound nt nk sk.le budget
  have proj : projectionLoss (D.arc W) k (D.err W) ≤
      ∑ i ∈ Finset.range k, D.err W i * (2 * (H * D.B) + D.err W i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have ik := Finset.mem_range.mp hi
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (D.max_tilt W wh ik) zero_le_two) le_rfl) (D.err_nn W ik)
  rw [← sub_le_iff_le_add', excess, le_div_iff₀ (sub_pos.mpr sk)]
  linarith only [cost, proj, D.trim_bound W wh, mul_le_mul_of_nonneg_left (D.energy_bound W) nk]

end Layout

end SquarePacking.Deficiency.StripCover
