module

public import SquarePacking.WastedSpace.BelowInteger.Bracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Relative side asymptotics for prescribed counts
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open Asymptotics FourAngles Real

/-- Relative correction for any sequence of nonsquare counts satisfying
the separation condition at the upper grid. No separation from the lower
grid is required. -/
theorem relative_side {K n : ℕ → ℕ} {a : ℕ → ℝ} (grow : Tendsto K atTop atTop)
    (ha : ∀ᶠ i in atTop, a i ∈ Ioo (0 : ℝ) 1)
    (area : ∀ᶠ i in atTop, √(n i : ℝ) = K i + a i)
    (gap : Tendsto (fun i => (1 - a i) * (K i : ℝ) ^ (3 / 7 : ℝ)) atTop atTop) :
    (fun i => minimumSide (n i) - √(n i : ℝ)) ~[atTop]
      (fun i => coefficientAt (a i) / 2 * (K i : ℝ) ^ (-(2 / 5) : ℝ)) := by
  apply IsLittleO.of_bound
  intro ε pe
  let u := min ε (1 / 2)
  have good : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min pe (by norm_num),(min_le_right ..).trans_lt (by norm_num)⟩
  filter_upwards [side_upper grow ha area gap good.1,side_lower grow ha area gap good,
    grow.eventually (eventually_gt_atTop 0),ha] with i hi lo pk live
  have pos := correction_pos (k := K i) (by positivity) live.2
  change ‖minimumSide (n i) - √(n i : ℝ) - correction (K i) (a i)‖ ≤
    ε * ‖correction (K i) (a i)‖
  rw [norm_of_nonneg pos.le,norm_eq_abs,abs_le]
  have slack := mul_le_mul_of_nonneg_right (show u ≤ ε from min_le_left ..) pos.le
  constructor <;> linarith only [hi,lo,slack]

end SquarePacking.WastedSpace.BelowInteger
