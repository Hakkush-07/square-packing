module

public import SquarePacking.WastedSpace.SharpWaste.Charging.RowShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounding the height contribution by a single lifted fit

After evaluating each face at its own center, a common real
lift suffices. The index shift costs a weight increment times
the total residual. Position errors multiply the slopes.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

namespace Interface

variable {ι : Type*} {η p q B d : ℝ} {D : Interface ι η p q} {prev : Equiv.Perm ι}

def massOfWeights (D : Interface ι η p q) := ∑ i ∈ D.indices, D.weight i

def deviations (s : ℝ) (T : Triple) :=
  |Real.tan T.left.angle - s| + |Real.tan T.right.angle - s|

theorem correction_bound (D : Interface ι η p q)
    (offset : ∀ i ∈ D.indices,
      let T := D.tiles i
      |T.base.center.1 - T.left.center.1 - q| ≤ B ∧ |T.right.center.1 - T.base.center.1 - p| ≤ B)
    (s : ℝ) : |D.sum (correction p q s)| ≤ B * D.sum (deviations s) := by
  unfold sum
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i hi
  let T := D.tiles i
  have off := offset i hi
  have dl : |T.base.center.1 - q - T.left.center.1| ≤ B :=
    (congrArg abs (sub_right_comm _ _ _)).trans_le off.1
  have dr : |T.base.center.1 + p - T.right.center.1| ≤ B := by
    rw [abs_sub_comm, ← sub_sub]
    exact off.2
  rw [abs_mul, abs_of_nonneg (D.range i hi).1, mul_left_comm B]
  apply mul_le_mul_of_nonneg_left _ (D.range i hi).1
  apply (abs_sub ..).trans
  unfold displacement deviations
  rw [abs_mul, abs_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right dl (abs_nonneg _))
    (mul_le_mul_of_nonneg_right dr (abs_nonneg _))

theorem drift_identity (D : Interface ι η p q) (one : p + q = 1) (c s m : ℝ) :
    D.drift + m * s = D.sum (fun T => residual c s T.left - residual c s T.right) +
      D.sum (correction p q s) + (m - D.massOfWeights) * s := by
  have h : D.drift + D.massOfWeights * s =
      D.sum (fun T => residual c s T.left - residual c s T.right) + D.sum (correction p q s) := by
    unfold drift sum massOfWeights
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linarith only [congrArg (fun y => D.weight i * y) (pitch_identity one c s (D.tiles i))]
  linarith only [h]

theorem Neighbors.loss_bound (N : D.Neighbors prev d) (one : p + q = 1)
    (offset : ∀ i ∈ D.indices,
      let T := D.tiles i
      |T.base.center.1 - T.left.center.1 - q| ≤ B ∧ |T.right.center.1 - T.base.center.1 - p| ≤ B)
    (c s m : ℝ) :
    D.loss (m * s) ≤ d * (∑ i ∈ D.indices, |Real.tan (D.tiles i).right.angle|) +
      2 * (d * (∑ i ∈ D.indices, |residual c s (D.tiles i).right|) +
        B * D.sum (deviations s) + |m - D.massOfWeights| * |s|) := by
  rw [loss, D.drift_identity one c]
  apply add_le_add N.index_error
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact add_le_add ((abs_add_le ..).trans
    (add_le_add (N.shift_sum (residual c s)) (D.correction_bound offset s))) le_rfl

end Interface

end SquarePacking.WastedSpace.SharpWaste.Charging
