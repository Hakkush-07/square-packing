module

public import SquarePacking.SquareCovering.Sharp.Enlargement
public import SquarePacking.SquareCovering.SharpComparison
import Mathlib.Tactic.Ring

/-! # Extra covering tiles and extra packing area at an integer grid -/

@[expose] public section
noncomputable section

open Filter Asymptotics
open scoped Topology

namespace SquarePacking.SquareCovering

open WastedSpace FourAngles

-- Enlarging the side by d adds two strips of area kd and a corner of
-- area d². Only the strips contribute on the scale of the extra tiles.
private theorem grid_areas {L : ℕ → ℝ}
    (lim : Tendsto (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) * (L k - k)) atTop
      (𝓝 sideCoefficient)) :
    (fun k : ℕ => 2 * k * (L k - k)) ~[atTop]
      (fun k : ℕ => Sharp.coefficient * (k : ℝ) ^ (3 / 5 : ℝ)) ∧
    (fun k : ℕ => L k ^ 2 - (k : ℝ) ^ 2) ~[atTop]
      (fun k : ℕ => Sharp.coefficient * (k : ℝ) ^ (3 / 5 : ℝ)) := by
  have strips : Tendsto (fun k : ℕ => 2 * k * (L k - k) / (k : ℝ) ^ (3 / 5 : ℝ))
      atTop (𝓝 Sharp.coefficient) := by
    rw [Sharp.coefficient_eq_twice]
    apply (lim.const_mul 2).congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [eq_div_iff (by positivity), mul_comm _ (L k - k), Transition.grid_scale hk]
  have shift : Tendsto (fun k : ℕ => L k - k) atTop (𝓝 0) :=
    Transition.shift_zero (lim.congr fun _ => mul_comm ..)
  have corner := (shift.pow 2).div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ⟨Sharp.equivalent_of_limit Sharp.coefficient_pos strips,
    Sharp.equivalent_of_limit Sharp.coefficient_pos ?_⟩
  have total := strips.add corner
  rw [add_zero] at total
  apply total.congr
  intro k
  rw [Function.comp_apply, ← add_div]
  ring

/-- The fewest extra tiles for a strict covering enlargement and the
extra area needed to pack one more tile have the same leading term. -/
theorem grid_thresholds :
    extra ⊤ ~[atTop] (fun k : ℕ => Sharp.coefficient * (k : ℝ) ^ (3 / 5 : ℝ)) ∧
    (fun k : ℕ => Sharp.coefficient * (k : ℝ) ^ (3 / 5 : ℝ)) ~[atTop]
      (fun k : ℕ => 2 * k * (minimumSide (k ^ 2 + 1) - k)) ∧
    (fun k : ℕ => 2 * k * (minimumSide (k ^ 2 + 1) - k)) ~[atTop]
      (fun k : ℕ => minimumSide (k ^ 2 + 1) ^ 2 - (k : ℝ) ^ 2) := by
  obtain ⟨strips, total⟩ := grid_areas first_extra_limit
  exact ⟨extra_asymptotic, strips.symm, strips.trans total.symm⟩

/-- The area comparison persists for every eventually positive number
of additional packed tiles that is little-o of k^(3/5). -/
theorem extra_equivalent_area {m : ℕ → ℕ} (pos : ∀ᶠ k in atTop, 1 ≤ m k)
    (small : (fun k => (m k : ℝ)) =o[atTop] (fun k : ℕ => (k : ℝ) ^ (3 / 5 : ℝ))) :
    extra ⊤ ~[atTop] (fun k : ℕ => minimumSide (k ^ 2 + m k) ^ 2 - (k : ℝ) ^ 2) := by
  have shift := (critical_count_limit pos small.tendsto_div_nhds_zero).1
  rw [zero_div, add_zero] at shift
  exact extra_asymptotic.trans (grid_areas shift).2.symm

end SquarePacking.SquareCovering
