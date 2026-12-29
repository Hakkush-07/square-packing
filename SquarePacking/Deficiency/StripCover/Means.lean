module

public import SquarePacking.Deficiency.StripCover.Stack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed tangent mean and its error

Use a lower weight at each center. The missing weight is at most
N times the Lipschitz constant, including at the ends of the support.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

variable {N : ℕ} (W : Window N) (S : Stack)

theorem tent_height (h : ℕ) (ph : 0 < h) (x : ℝ) : (tent h ph).weight x ≤ 1 / h := by
  have hh : 0 < (h : ℝ) := by exact_mod_cast ph
  change max 0 (h - |x - h|) / (h : ℝ) ^ 2 ≤ 1 / h
  rw [div_le_div_iff₀ (by positivity) hh, one_mul, sq]
  exact mul_le_mul_of_nonneg_right (max_le hh.le (sub_le_self _ (abs_nonneg _))) hh.le

theorem Stack.tilt_bound {H : ℝ} (wh : ∀ x, W.weight x ≤ H) :
    |S.tilt W| ≤ H * S.slopes N := by
  have nh := (W.positive 0).trans (wh _)
  unfold Stack.tilt Stack.slopes
  rw [Finset.sum_range_succ _ N, mul_add, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_add_of_le_of_nonneg _ (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_of_nonneg (W.lower_nn _)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact max_le nh ((sub_le_self _ (by have := W.nn; positivity)).trans (wh _))

theorem Stack.tilt_close {b d : ℝ}
    (near : ∀ j ≤ N, |slope (S.tile j) - b| ≤ d) :
    |S.tilt W - b| ≤ d + (N : ℝ) * W.rate * |b| := by
  let l := fun j => W.lower (Window.center S.phase j)
  let w := fun j : ℕ => W.weight (S.phase + j)
  have mass : (∑ j ∈ Finset.range N, w j) = 1 := W.mass _ S.reduced
  have step (j : ℕ) (hj : j ∈ Finset.range N) :
      |l j * slope (S.tile j) - w j * b| ≤ w j * d + W.rate * |b| := by
    have h : |Window.center S.phase j - (S.phase + j)| ≤ 1 / 2 := by
      unfold Window.center
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have le : l j ≤ w j := W.lower_le h
    have diff : |l j - w j| ≤ W.rate := by
      have lip := (W.lip ..).trans (mul_le_mul_of_nonneg_left h W.nn)
      rw [abs_of_nonpos (sub_nonpos.mpr le)]
      have a : W.weight (Window.center S.phase j) - W.rate / 2 ≤ l j := le_max_right ..
      unfold w
      linarith only [a, (abs_le.mp lip).1]
    rw [show l j * slope (S.tile j) - w j * b =
      l j * (slope (S.tile j) - b) + (l j - w j) * b by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (W.lower_nn _)]
    exact add_le_add (mul_le_mul le (near _ (Nat.le_of_lt (Finset.mem_range.mp hj)))
      (abs_nonneg _) (W.positive _)) (mul_le_mul_of_nonneg_right diff (abs_nonneg b))
  have r := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum step)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    mass, one_mul, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at r
  exact r

end SquarePacking.Deficiency.StripCover
