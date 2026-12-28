module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prices for the two kinds of error at the end of a window -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

def holePrice (A : ℝ) := 8 * A * (diskArea 12).toReal + 8 * π

theorem holePrice_pos {A : ℝ} (ha : 0 < A) : 0 < holePrice A := by
  unfold holePrice
  positivity

theorem return_price {A γ W : ℝ} {U B : Set Point} (ha : 0 < A)
    (nw : 0 ≤ W) (hu : volume U ≤ ENNReal.ofReal W) (fin : volume B ≠ ⊤) :
    returnCost A γ U B ≤ ENNReal.ofReal (holePrice A * W + 36 * π * γ ^ 2 * volume.real B) := by
  unfold returnCost
  apply le_trans (b := 2 * (2 * (ENNReal.ofReal (2 * A) * (diskArea 12 * ENNReal.ofReal W))) +
    ENNReal.ofReal (2 * π) * (2 * (2 * ENNReal.ofReal W +
      ENNReal.ofReal (9 * γ ^ 2) * volume B)))
  · gcongr
  have eq : holePrice A * W + 36 * π * γ ^ 2 * volume.real B =
      2 * (2 * (2 * A * ((diskArea 12).toReal * W))) +
        2 * π * (2 * (2 * W + 9 * γ ^ 2 * (volume B).toReal)) := by
    unfold holePrice
    rw [measureReal_def]
    ring
  rw [eq]
  simp (disch := positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul,
    ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal fin,ENNReal.ofReal_toReal (diskArea_ne_top _),
    le_refl]

end SquarePacking.WastedSpace.SharpWaste.Gap
