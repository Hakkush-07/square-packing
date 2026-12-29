module

public import SquarePacking.Deficiency.StripCover.Interface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing the two weighted face positions

Use the lower weights and their complements in the full weights.
Each is nonnegative. Changing columns costs the actual row shift
times the Lipschitz constant and the right face displacement.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered Window

variable {N : ℕ} {L R : Stack} {X m ε : ℝ}

private theorem lower_pair {w a b x y H K D : ℝ}
    (na : 0 ≤ a) (aw : a ≤ w) (wh : w ≤ H)
    (order : x ≤ y + D) (nd : 0 ≤ D) (dif : |a - b| ≤ K) :
    a * x - b * y ≤ H * D + K * |y| := by
  have h : (a - b) * y ≤ K * |y| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right dif (abs_nonneg y))
  linarith only [h, mul_le_mul_of_nonneg_left order na,
    mul_le_mul_of_nonneg_right (aw.trans wh) nd]

private theorem both_pairs {w a b x y H K D : ℝ}
    (na : 0 ≤ a) (aw : a ≤ w) (wh : w ≤ H)
    (order : x ≤ y + D) (nd : 0 ≤ D) (dif : |a - b| ≤ K) :
    w * x - w * y ≤ H * D ∧ a * x - b * y ≤ H * D + K * |y| ∧
      (w * x - w * y) - (a * x - b * y) ≤ H * D + K * |y| := by
  refine ⟨?_, lower_pair na aw wh order nd dif, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left order (na.trans aw),
      mul_le_mul_of_nonneg_right wh nd]
  have sub : |w - a - (w - b)| ≤ K := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact dif
  linarith only [lower_pair (sub_nonneg.mpr aw) (sub_le_self w na) wh order nd sub]

def trimCost (L R : Stack) (N : ℕ) (ε H : ℝ) :=
  H * (4 * ε * (L.slopes N + R.slopes N))

theorem Interface.weighted (J : Interface L R N X m ε) (W : Window N)
    {H u : ℝ} (nh : 0 ≤ H) (wh : ∀ y, W.weight y ≤ H)
    (cost : W.rate * R.variation N X (-1) ≤ u) (z : ℝ) :
    let D := trimCost L R N ε H
    let U := u * |saw z L.phase - saw z R.phase|
    let F := L.trace W X 1 z - R.trace W X (-1) z
    let M := L.offset W X 1 + L.tilt W * saw z L.phase -
      (R.offset W X (-1) + R.tilt W * saw z R.phase)
    F ≤ D ∧ M ≤ D + U ∧ F - M ≤ D + U := by
  intro D U F M
  let s := |saw z L.phase - saw z R.phase|
  let d := fun j => 4 * ε * (|slope (L.atCut z j)| + |slope (R.atCut z j)|)
  let f := fun j => W.weight (label z j) * L.position X 1 z j -
    W.weight (label z j) * R.position X (-1) z j
  let g := fun j => L.weight W z j * L.position X 1 z j -
    R.weight W z j * R.position X (-1) z j
  have sumF : F = ∑ j ∈ Finset.range N, f j := by
    unfold f
    rw [Finset.sum_sub_distrib]
    rfl
  have sumM : M = ∑ j ∈ Finset.range N, g j := by
    unfold g
    rw [Finset.sum_sub_distrib, L.read, R.read]
  have row (j) (hj : j ∈ Finset.range N) :
      f j ≤ H * d j ∧ g j ≤ H * d j + W.rate * s * |R.position X (-1) z j| ∧
        f j - g j ≤ H * d j + W.rate * s * |R.position X (-1) z j| :=
    both_pairs (W.lower_nn _) (L.weight_le W z j) (wh _) (J.order z hj)
      (by have := J.pos; positivity) (L.weight_change W R z j)
  have pe := J.pos
  have b : (∑ j ∈ Finset.range N, H * d j) ≤ D := by
    unfold d D trimCost
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (L.sum_atCut z N (fun q => |slope q|) (fun _ => abs_nonneg _))
      (R.sum_atCut z N (fun q => |slope q|) (fun _ => abs_nonneg _))) (by positivity)) nh
  have add : (∑ j ∈ Finset.range N, (H * d j + W.rate * s * |R.position X (-1) z j|)) ≤
      D + U := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum _ _ (W.rate * s), mul_right_comm W.rate]
    apply add_le_add b
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (R.position_bound X (-1) z N) W.nn).trans cost) (abs_nonneg _)
  rw [sumF, sumM, ← Finset.sum_sub_distrib]
  exact ⟨(Finset.sum_le_sum fun j hj => (row j hj).1).trans b,
    (Finset.sum_le_sum fun j hj => (row j hj).2.1).trans add,
    (Finset.sum_le_sum fun j hj => (row j hj).2.2).trans add⟩

end SquarePacking.Deficiency.StripCover
