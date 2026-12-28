module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PairAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two exterior phases of a span

Choose the outer times five units from the board, on the integer
grid of the corresponding edge. The identity then holds even at
a point where the character takes its background value.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

theorem left_phase (hl : 0 ≤ L) (d : TransportDirection) {z : ℝ} (hz : z ∈ Icc 0 L) :
    phaseSection P.pinwheelCompletion d (-5) z = 1 :=
  entry_phase P hl d (by norm_num) (by simpa using gridPhase_intCast (-5)) hz

theorem right_horizontal (hl : 0 ≤ L) {z : ℝ} (hz : z ∈ Icc 0 L) :
    horizontalCharacter P.pinwheelCompletion (L + 5,z) = gridPhase L := by
  have v := Quarter.turned_phase P hl (L + 5,z)
  have h : verticalCharacter (Quarter.packing P).pinwheelCompletion
      (boardTurn L (L + 5,z)) = 1 := by
    rw [show boardTurn L (L + 5,z) = (z,-5) by ext <;> simp [boardTurn]]
    exact left_phase _ hl .vertical hz
  rw [v] at h
  rw [← Quarter.reverse_twice L (horizontalCharacter _ _),h,Quarter.reversePhase]
  simp

theorem right_phase (hl : 0 ≤ L) (d : TransportDirection) {z : ℝ} (hz : z ∈ Icc 0 L) :
    phaseSection P.pinwheelCompletion d (L + 5) z = gridPhase L := by
  cases d with
  | horizontal => exact right_horizontal P hl hz
  | vertical =>
    change verticalCharacter P.pinwheelCompletion (z,L + 5) = _
    rw [← Quarter.turned_cross P hl]
    exact right_horizontal _ hl (z := L - z) ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩

theorem phase_section_cross {ι : Type} (tile : ι → UnitSquare) (d : TransportDirection)
    (y z : ℝ) : crossPhase tile d y z = phaseSection tile (across d) y z := by
  cases d <;> rfl

theorem across_twice (d : TransportDirection) : across (across d) = d := by cases d <;> rfl

theorem cross_magnitude {ι : Type} (tile : ι → UnitSquare) (δ : ℝ)
    (d : TransportDirection) (z : Point) :
    magnitude tile δ (across d) z = magnitude tile δ d z.swap := by
  cases d <;> rfl

end SquarePacking.WastedSpace.SharpWaste.Spans
