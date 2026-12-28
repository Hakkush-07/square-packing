module

public import SquarePacking.WastedSpace.SharpWaste.Spans.FiniteEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bound the two charges on either span by the common budget
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

theorem span_le_six {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {α : Type} [Fintype α] (Q : α → Tube tile δ) (R : α → Work) (long : α → Bool)
    (W μ : ℝ) (ν : α → Measure ℝ) (d : TransportDirection) {a b : ℝ} (le : a ≤ b) :
    spanCost Q R long W μ ν d a b ≤ six Q R long W μ ν := by
  have h := span_split Q R long W μ ν d le (le_refl b)
  apply (le_add_right le_rfl |>.trans h).trans
  rw [six_eq]
  cases d
  · apply le_add_right
    exact add_le_add (le_add_left le_rfl) le_rfl
  exact add_le_add (le_add_right (le_add_right (le_add_left le_rfl))) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Spans
