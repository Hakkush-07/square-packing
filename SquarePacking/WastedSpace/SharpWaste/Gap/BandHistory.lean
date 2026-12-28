module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryTests
public import SquarePacking.WastedSpace.SharpWaste.Gap.BandMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The occupation estimate on the measured grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q S σ η y B H τ : ℝ} {T : Set ℝ}
variable {side : Bool} {l u t short E v e rate b allowance : ℝ} {g stride m : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R j side p q y l u B H τ t short S η E g stride m v e rate b allowance ok)

namespace BandMesh

def heights := Msh.nodes.heights Msh.base (stride * v)

def labelsAt (i : ℕ) := (f j).flow.label (Msh.heights i, y)

def timed := Msh.nodes.steps (stepStarts Msh.blocks g Msh.missing)

theorem retained (i : ℕ) :
    ok (Msh.heights i) ∧ ObservedRun f R j p q y B H τ Msh.labels (Msh.heights i) :=
  ((Msh.nodes.sample (D := fun z => bandWidths P (f j).flow j p y z) Msh.sample).1 i).2

theorem ordered : Monotone Msh.labelsAt ∨ Antitone Msh.labelsAt :=
  (Msh.nodes.ordered Msh.base (stride * v)).imp
    ((ordered_labels (f j).flow y).monotone.comp)
    ((ordered_labels (f j).flow y).monotone.comp_antitone)

def history :=
  ∑ i ∈ Msh.timed, ∫⁻ z, stepHistory P (axis (!j)) p (f (!j)).flow (f j).flow
    (Msh.intervals i) (Msh.labelsAt i) (Msh.labelsAt (i + 1)) z

/-- No transport assumption on the high sets between the leaves.
The maximum flight time multiplies the exceptional area, one flux
integral and the summed errors of the starting observations. -/
theorem history_le {Q : Set Point} {bit : Point → ℝ} {radius A cost width : ℝ} {U : Set ℝ}
    (pair : TransversePair (f (!j)).flow (f j).flow)
    (clean : CleanBits P (axis (!j)) p Q bit)
    (board : Icc 0 L ⊆ Icc s r) (size : |stride * v| ≤ radius)
    (test : ∀ z, ok z → AvoidsArea (f j).flow L y τ Q z ∧
      FlightTest (f (!j)).flow (f j).flow r y radius A cost width U z) :
    Msh.history ≤ historyCost (2 * (|stride * v| + 2 * cost)) τ Msh.timed.card (volume Q)
      (∫⁻ t, lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t) := by
  refine raw_history pair clean (separated_chain Msh.ordered Msh.timed) Msh.intervals ?_ ?_
  · intro i hi
    have le := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
    exact history_trace (test _ (Msh.retained i).1).1 (Msh.retained i).2 (Msh.matched i le)
  intro i hi z hz
  have diff : |Msh.heights (i + 1) - Msh.heights i| = |stride * v| := by
    rw [heights,Msh.nodes.timed hi,add_sub_cancel_left]
  have step := (test _ (Msh.retained i).1).2.2 _ (diff.trans_le size) z (board hz)
  simpa only [labelsAt,diff] using step.1

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
