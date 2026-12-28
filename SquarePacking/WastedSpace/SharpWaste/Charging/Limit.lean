module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The diagonal limit in the common budget

The waste divided by E need only stay bounded. All selections,
schedules and interpolation intervals can change with the board.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

open Filter

theorem multiplier_limit {m ε u : ℕ → ℝ}
    (mass : Tendsto m atTop (nhds 1)) (width : Tendsto ε atTop (nhds 0))
    (loss : Tendsto u atTop (nhds 0)) :
    Tendsto (fun j => multiplier (m j) (ε j) (u j)) atTop (nhds 2) := by
  simpa [multiplier] using
    ((width.const_add 1).div mass one_ne_zero).mul (loss.const_add 2)

theorem cubic_reset {k : ℕ → ℝ} (grow : Tendsto k atTop atTop) :
    Tendsto (fun j => k j / (k j) ^ 3) atTop (nhds 0) := by
  have inv := tendsto_inv_atTop_zero.comp grow
  apply (show Tendsto (fun j => (k j)⁻¹ ^ 2) atTop (nhds 0) by
    simpa using inv.pow 2).congr'
  filter_upwards [grow.eventually (eventually_gt_atTop 0)] with j pos
  field_simp

/-- With z the six normalized terms and w the normalized waste,
this is the constant-test version of (5.1). -/
theorem six_limit {z : ℕ → ℝ≥0∞} {w m ε u k N : ℕ → ℝ} {C D : ℝ}
    (mass : Tendsto m atTop (nhds 1)) (width : Tendsto ε atTop (nhds 0))
    (loss : Tendsto u atTop (nhds 0)) (reset : Tendsto (fun j => k j / N j) atTop (nhds 0))
    (bounded : ∀ᶠ j in atTop, 0 ≤ w j ∧ w j ≤ D)
    (estimate : ∀ᶠ j in atTop, z j ≤
      ENNReal.ofReal (multiplier (m j) (ε j) (u j) * w j + 25 * C * (k j / N j))) :
    ∀ t > (0 : ℝ), ∀ᶠ j in atTop, z j ≤ ENNReal.ofReal (2 * w j + t) := by
  have err : Tendsto (fun j => |multiplier (m j) (ε j) (u j) - 2| * D +
      25 * C * (k j / N j)) atTop (nhds 0) := by
    simpa using ((((multiplier_limit mass width loss).sub_const 2).abs.mul_const D).add
      (reset.const_mul (25 * C)))
  intro t ht
  filter_upwards [estimate,bounded,err.eventually (gt_mem_nhds ht)] with j bound b small
  change |multiplier (m j) (ε j) (u j) - 2| * D + 25 * C * (k j / N j) < t at small
  apply bound.trans
  apply ENNReal.ofReal_le_ofReal
  linarith only [small,mul_le_mul (le_abs_self (multiplier (m j) (ε j) (u j) - 2)) b.2
    b.1 (abs_nonneg _)]

end SquarePacking.WastedSpace.SharpWaste.Charging
