module

public import SquarePacking.WastedSpace.SharpWaste.Charging.TrimCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summation by parts along a finite upper row

The shift can wrap around a padded endpoint. The left
neighbor is needed only where the weight is nonzero, so no
periodicity is imposed on the tiles or the phase.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

namespace Interface

variable {ι : Type*} {η p q : ℝ} {D : Interface ι η p q}

structure Neighbors (D : Interface ι η p q) (prev : Equiv.Perm ι) (d : ℝ) : Prop where
  forward : ∀ i ∈ D.indices, prev i ∈ D.indices
  back : ∀ i ∈ D.indices, prev.symm i ∈ D.indices
  matchTile : ∀ i ∈ D.indices, D.weight i ≠ 0 → (D.tiles i).left = (D.tiles (prev i)).right
  step : ∀ i ∈ D.indices, |D.weight (prev.symm i) - D.weight i| ≤ d

variable {prev : Equiv.Perm ι} {d : ℝ}

theorem Neighbors.shift_sum (N : D.Neighbors prev d) (f : UnitSquare → ℝ) :
    |D.sum (fun T => f T.left - f T.right)| ≤
      d * ∑ i ∈ D.indices, |f (D.tiles i).right| := by
  have eq : (∑ i ∈ D.indices, D.weight i * f (D.tiles i).left) =
      ∑ i ∈ D.indices, D.weight (prev.symm i) * f (D.tiles i).right := by
    apply Finset.sum_bij' (fun i _ => prev i) (fun i _ => prev.symm i) N.forward N.back
      (fun _ _ => prev.symm_apply_apply _) (fun _ _ => prev.apply_symm_apply _)
    intro i hi
    rw [prev.symm_apply_apply]
    by_cases zero : D.weight i = 0
    · simp [zero]
    rw [N.matchTile i hi zero]
  unfold sum
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (N.step i hi) (abs_nonneg _)

theorem Neighbors.index_error (N : D.Neighbors prev d) :
    |D.shift| ≤ d * ∑ i ∈ D.indices, |Real.tan (D.tiles i).right.angle| :=
  N.shift_sum (fun r => Real.tan r.angle)

/-- Error in fitting the bottom of the upper tile by c + s x,
evaluated at its own center coordinate. -/
def residual (c s : ℝ) (r : UnitSquare) :=
  face r (-(1 / 2)) r.center.1 - c - s * r.center.1

def displacement (s : ℝ) (r : UnitSquare) (x : ℝ) :=
  (x - r.center.1) * (Real.tan r.angle - s)

def correction (p q s : ℝ) (T : Triple) :=
  displacement s T.left (T.base.center.1 - q) -
    displacement s T.right (T.base.center.1 + p)

theorem pitch_identity (one : p + q = 1) (c s : ℝ) (T : Triple) :
    T.pitchTerm p q + s =
      residual c s T.left - residual c s T.right + correction p q s T := by
  unfold Triple.pitchTerm Triple.hL Triple.hR residual correction displacement face
  linarith only [congrArg (fun y => s * y) one]

end Interface

end SquarePacking.WastedSpace.SharpWaste.Charging
