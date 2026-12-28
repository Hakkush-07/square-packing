module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy estimates in the scaled variables
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter

/-- The constant is fixed before specifying the profile accuracy. -/
def penalty (a T u : ℝ) := 4 * (T + a) + T ^ 2 / u

variable {a T u v g p α η : ℝ}

theorem penalty_pos (pa : 0 < a) (pt : 0 < T) (pu : 0 < u) :
    0 < penalty a T u := by unfold penalty; positivity

/-- Inside the principal interval, either the actual magnitude is large
enough to absorb the width error, or its distance to the profile is large. -/
theorem band_inside (pa : 0 < a) (pt : 0 < T) (pu : 0 < u) (pv : 0 < v)
    (tiny : 36 * u ≤ a) (room : 36 * u * (T + a) ≤ v * a ^ 2)
    (ng : 0 ≤ g) (bg : g ≤ T) (low : a - 9 * u ≤ p) (high : p ≤ a + u) :
    |g ^ 2 - a ^ 2| ≤ v * g ^ 2 + penalty a T u * |g - p| := by
  have cost : |g ^ 2 - a ^ 2| ≤ (T + a) * |g - p| + 9 * u * (T + a) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ g + a)]
    have near : |g - a| ≤ |g - p| + 9 * u := abs_le.mpr
      ⟨by linarith [neg_le_abs (g - p)],by linarith [le_abs_self (g - p)]⟩
    exact (mul_le_mul (show g + a ≤ T + a by linarith) near (abs_nonneg _) (by positivity)).trans
      (by linarith)
  have big : 4 * (T + a) ≤ penalty a T u :=
    le_add_of_nonneg_right (by positivity)
  have mul := mul_le_mul_of_nonneg_right big (abs_nonneg (g - p))
  by_cases h : a ≤ 2 * g
  · have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pa.le h 2) pv.le
    linarith only [sq,cost,room,mul,mul_nonneg (show 0 ≤ T + a by positivity)
      (abs_nonneg (g - p))]
  have dist : 9 * u ≤ |g - p| := by linarith [neg_le_abs (g - p)]
  linarith only [mul,cost,mul_le_mul_of_nonneg_right dist (show 0 ≤ T + a by positivity),
    mul_nonneg pv.le (sq_nonneg g),mul_pos pu (show 0 < T + a by positivity)]

/-- Outside, a low tile pays through the small moment. On any other
tile the separation from the profile costs at least u in scaled units. -/
theorem band_outside (pa : 0 < a) (pt : 0 < T) (pu : 0 < u) (ph : 0 < η)
    (ng : 0 ≤ g) (bg : g ≤ T) (alt : α ≤ η ∨ (a - u ≤ α ∧ p ≤ a - 2 * u)) :
    g ^ 2 ≤ min g η ^ 2 + penalty a T u * (|g - α| + |g - p|) := by
  have pc := penalty_pos pa pt pu
  rcases alt with small|⟨large,low⟩
  · by_cases h : g ≤ η
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right (le_of_not_ge h),← sub_le_iff_le_add',sq_sub_sq]
    have b : g + η ≤ penalty a T u := by
      unfold penalty
      linarith [show 0 < T ^ 2 / u by positivity]
    exact mul_le_mul b (by linarith [le_abs_self (g - α),abs_nonneg (g - p)])
      (by linarith) pc.le
  have dist : u ≤ |g - α| + |g - p| := by
    linarith [neg_le_abs (g - α),le_abs_self (g - p)]
  have fee : T ^ 2 ≤ penalty a T u * u := by
    rw [← div_le_iff₀ pu]
    exact le_add_of_nonneg_left (by positivity)
  exact (pow_le_pow_left₀ ng bg 2).trans (fee.trans
    ((mul_le_mul_of_nonneg_left dist pc.le).trans (le_add_of_nonneg_left (sq_nonneg _))))

end SquarePacking.WastedSpace.SharpWaste.Typical
