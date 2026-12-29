module

public import SquarePacking.Deficiency.MovingWindows.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two endpoint values of the short potential

The cap is 2Ke, the floor is ξe and the penalty is the averaged angle
divided by the auxiliary parameter. The penalty is compared at the two
endpoints only. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

def potential (cap floor x s a : ℝ) :=
  max (min |s| cap - cut floor |x - s| - 2 * floor - a) 0

theorem potential_bound {cap c a : ℝ} (hk : 0 ≤ cap) (hc : 0 ≤ c) (ha : 0 ≤ a) (x s : ℝ) :
    potential cap c x s a ∈ Icc 0 (min cap (cut c |x|)) := by
  refine ⟨le_max_right .., max_le (le_min ?_ ?_) (le_min hk (le_max_right ..))⟩
  · linarith [min_le_right |s| cap, show 0 ≤ cut c |x - s| from le_max_right ..]
  apply le_trans _ (show |x| - c ≤ cut c |x| from le_max_left ..)
  have h := abs_sub_abs_le_abs_sub s x
  rw [abs_sub_comm] at h
  linarith [min_le_left |s| cap, show |x - s| - c ≤ cut c |x - s| from le_max_left ..]

theorem potential_change (cap c x y s t a b : ℝ) :
    |potential cap c y t b - potential cap c x s a| ≤
      |cut c |y - t| - cut c (abs (x - s))| + |t - s| + |b - a| := by
  apply (abs_max_sub_max_le_abs ..).trans
  rw [sub_sub_sub_comm, sub_sub_sub_cancel_right]
  apply (abs_sub ..).trans
  apply add_le_add _ le_rfl
  rw [sub_sub_sub_comm, add_comm]
  apply (abs_sub ..).trans
  apply add_le_add _ le_rfl
  exact (abs_min_sub_min_le_max ..).trans
    (max_le (abs_abs_sub_abs_le_abs_sub ..) (by rw [sub_self, abs_zero]; exact abs_nonneg _))

/-- Endpoint distance in integrated units. -/
def distance (M : ℝ) (g : ℝ → ℝ) (a b : ℝ) :=
  ENNReal.ofReal M * ENNReal.ofReal |g b - g a|

theorem distance_triangle (M : ℝ) (g : ℝ → ℝ) (a b c : ℝ) :
    distance M g a c ≤ distance M g a b + distance M g b c := by
  unfold distance
  rw [← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), add_comm]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (abs_sub_le ..)) _

theorem potential_cost (M cap c : ℝ) (g s a : ℝ → ℝ) {l r : ℝ} (lr : l ≤ r) :
    distance M (fun t => potential cap c (g t) (s t) (a t)) l r ≤
      distance M (fun t => cut c (difference g s t)) l r +
        variation M s l r + distance M a l r := by
  have h := ENNReal.ofReal_le_ofReal (potential_change cap c (g l) (g r) (s l) (s r) (a l) (a r))
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at h
  apply (mul_le_mul_right h (ENNReal.ofReal M)).trans
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add le_rfl (endpoint_le s M lr)) le_rfl

end SquarePacking.Deficiency.MovingWindows
