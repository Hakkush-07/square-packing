module

public import SquarePacking.Deficiency.Rectangle.Diagonal
public import SquarePacking.Deficiency.SharpLimit
import Mathlib.Tactic.FieldSimp

/-! # The factor of two between one-sided and square compression

The right-band estimate supplies the one-sided upper bound. The upper
bound for square compression is the separate input to the square limit.
-/

public section

open Filter Topology

namespace SquarePacking.Deficiency.Rectangle

private theorem half_of_limits {f g : ℕ → ℕ}
    (one : Tendsto (fun k : ℕ => (f k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)) atTop (𝓝 kappa))
    (both : Tendsto (fun k : ℕ => (g k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)) atTop (𝓝 Wall.critical)) :
    Tendsto (fun k => (f k : ℝ) / g k) atTop (𝓝 (1 / 2 : ℝ)) := by
  have lim := one.div both Wall.critical_pos.ne'
  have half : kappa / Wall.critical = 1 / 2 := by
    rw [critical_eq_twice_kappa]
    have := kappa_pos
    field_simp
  rw [half] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact div_div_div_cancel_right₀ (by positivity : (k : ℝ) ^ (3 / 8 : ℝ) ≠ 0) _ _

/-- Ratio of the first successful deletion counts. -/
theorem diagonal_ratio (band : HosonoBand)
    (upper : limsup Thresholds.gridRatio atTop ≤ Wall.critical) :
    Tendsto (fun k : ℕ => (horizontalDeficiency k k : ℝ) / packingDeficiency k)
      atTop (𝓝 (1 / 2 : ℝ)) :=
  half_of_limits (diagonal_limit band) (SharpLimit.deficiency_limit upper)

/-- Ratio of the last deletion counts preserving optimality. -/
theorem diagonal_cStar_ratio (band : HosonoBand)
    (upper : limsup Thresholds.gridRatio atTop ≤ Wall.critical) :
    Tendsto (fun k : ℕ => (cStarRect k k : ℝ) / cStar k) atTop (𝓝 (1 / 2 : ℝ)) :=
  half_of_limits (diagonal_cStar_limit band) (SharpLimit.grid_limit upper)

end SquarePacking.Deficiency.Rectangle
