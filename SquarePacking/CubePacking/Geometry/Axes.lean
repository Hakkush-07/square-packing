module

public import Mathlib.Data.Fin.Basic

/-! # The three coordinate axes shared by frames and finite tests -/

@[expose] public section
namespace SquarePacking.CubePacking.TwentyTwo

abbrev Axis := Fin 3

theorem other_axes (i : Axis) : ∃ j k : Axis, i ≠ j ∧ j ≠ k ∧ k ≠ i := by
  revert i
  decide

theorem remaining_axis {i j : Axis} (h : i ≠ j) : ∃ k : Axis, j ≠ k ∧ k ≠ i := by
  revert i j
  decide

end SquarePacking.CubePacking.TwentyTwo
