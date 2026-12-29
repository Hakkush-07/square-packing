module

public import SquarePacking.Deficiency.MovingWindows.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One frozen slope per complete slab

Interpolation is applied to the magnitude before the floor. With the
reference frozen at the upper end, the endpoint charge is supplied by
the existing fixed-slope estimate. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

def difference (g s : ℝ → ℝ) (t : ℝ) := |g t - s t|

def frozen (g s : ℝ → ℝ) (M c t : ℝ) :=
  slabCost (fun x => |g x - s (t + 1 / 8)|) id M c t

theorem endpoint_le (g : ℝ → ℝ) (M : ℝ) {l r : ℝ} (lr : l ≤ r) :
    ENNReal.ofReal M * ENNReal.ofReal |g r - g l| ≤ variation M g l r := by
  have h := eVariationOn.edist_le g (right_mem_Icc.mpr lr) (left_mem_Icc.mpr lr)
  rw [edist_dist, Real.dist_eq] at h
  exact mul_le_mul_right h _

theorem moving_slab (g s : ℝ → ℝ) (M c t : ℝ) :
    slabCost (difference g s) id M c t ≤
      frozen g s M c t + variation M s (t - 1 / 8) (t + 1 / 8) := by
  let l := t - 1 / 8
  let r := t + 1 / 8
  have lr : l < r := by unfold l r; linarith
  let h := fun x => |g x - s r|
  let f := fun x => cut (c / M) (interpolate h l r x)
  have fl : f l = cut (c / M) (h l) := by simp [f, interpolate]
  have fr : f r = cut (c / M) (h r) := by
    simp [f, interpolate, div_self (sub_ne_zero.mpr lr.ne')]
  have a : |cut (c / M) (h l) - cut (c / M) (difference g s l)| ≤ |s r - s l| := by
    apply (cut_lipschitz ..).trans
    exact (abs_abs_sub_abs_le_abs_sub (g l - s r) (g l - s l)).trans_eq
      (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
  have step : |cut (c / M) (difference g s r) - cut (c / M) (difference g s l)| ≤
      |f r - f l| + |s r - s l| := by
    rw [fl, fr]
    exact (abs_sub_le _ (cut (c / M) (h l)) _).trans (add_le_add le_rfl a)
  apply (mul_le_mul_right (interpolation_variation (difference g s) (c / M) lr)
    (ENNReal.ofReal M)).trans
  apply (mul_le_mul_right (ENNReal.ofReal_le_ofReal step) (ENNReal.ofReal M)).trans
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), mul_add]
  exact add_le_add (endpoint_le f M lr.le) (endpoint_le s M lr.le)

theorem difference_change (g s : ℝ → ℝ) (x y : ℝ) :
    |difference g s x - difference g s y| ≤ |g x - g y| + |s x - s y| := by
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [sub_sub_sub_comm]
  exact abs_sub ..

end SquarePacking.Deficiency.MovingWindows
