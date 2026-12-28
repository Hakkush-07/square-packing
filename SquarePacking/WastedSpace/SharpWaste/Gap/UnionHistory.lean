module

public import SquarePacking.WastedSpace.SharpWaste.Gap.UnionFlight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The history of expansion in the first coordinates of each growth block -/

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

def expanding :=
  ∑ i ∈ Msh.growth, ∫⁻ z, unionFlight P (axis (!j)) p (f (!j)).flow (f j).flow
    y side (Msh.firstLabel i) (Msh.labelsAt i) (Msh.labelsAt (i + 1))
    (Msh.nodes.running Msh.onSide i) z

theorem expansion_error {dur : ℝ} (pair : TransversePair (f (!j)).flow (f j).flow)
    (hy : y ∈ Icc 0 L)
    (short : ∀ i ∈ Msh.timed, ∀ z, leafX (f (!j)).flow (f j).flow (Msh.labelsAt i) z ∈ Icc 0 L →
      |leafTime (f (!j)).flow (f j).flow (Msh.labelsAt (i + 1)) z -
        leafTime (f (!j)).flow (f j).flow (Msh.labelsAt i) z| ≤ dur) :
    Msh.expanding ≤ Msh.blockHistory + ENNReal.ofReal dur * Msh.blockMass Msh.overhang := by
  let G := (f j).flow
  let F := (f (!j)).flow
  have m (i) : MeasurableSet (Msh.nodes.running Msh.onSide i) := by
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => (Msh.intervals k).labels_measurable pair _ _
  let err := fun i => ∫⁻ z, originHistory P (axis (!j)) p F G (Msh.intervals i) side
    (Msh.firstLabel i) (Msh.labelsAt i) (Msh.labelsAt (i + 1)) z
  have le : (∑ i ∈ Msh.growth, err i) ≤ Msh.blockHistory :=
    Finset.sum_le_sum_of_subset (fun i hi => (Msh.ordinary hi).1)
  apply le_trans _ (add_le_add le le_rfl)
  rw [blockMass,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => union_step pair hy (m i)
    (Msh.nodes.contains Msh.onSide (Msh.ordinary hi).1) (short i (Msh.ordinary hi).1)

/-- The extra phase error is the duration of a whole block times
the exceptional cost in (17), plus the summed changes of coordinates.
There is no factor equal to the number of blocks. -/
theorem union_history {radius speed cost width : ℝ} {U : Set ℝ}
    (pair : TransversePair (f (!j)).flow (f j).flow) (pg : 0 < g) (hy : y ∈ Icc 0 L)
    (board : Icc 0 L ⊆ Icc s r) (size : |stride * v| ≤ radius)
    (test : ∀ z, ok z → FlightTest (f (!j)).flow (f j).flow r y radius speed cost width U z) :
    let t := ENNReal.ofReal (1 - cos p)
    let D := ENNReal.ofReal (2 * (|stride * v| + 2 * cost))
    let V := ∫⁻ t, lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t
    t * Msh.expanding ≤ t * Msh.blockHistory +
      D * (g * (ENNReal.ofReal Msh.mesh.exceptional + t * (g * V))) := by
  intro t D V
  have short (i) (hi : i ∈ Msh.timed) (z)
      (hz : leafX (f (!j)).flow (f j).flow (Msh.labelsAt i) z ∈ Icc 0 L) :
      |leafTime (f (!j)).flow (f j).flow (Msh.labelsAt (i + 1)) z -
        leafTime (f (!j)).flow (f j).flow (Msh.labelsAt i) z| ≤ 2 * (|stride * v| + 2 * cost) := by
    have diff : |Msh.heights (i + 1) - Msh.heights i| = |stride * v| := by
      rw [heights,Msh.nodes.timed hi,add_sub_cancel_left]
    have step := (test _ (Msh.retained i).1).2 _ (diff.trans_le size) z (board hz)
    rw [diff] at step
    exact step.1
  apply (mul_le_mul_right (Msh.expansion_error pair hy short) t).trans
  rw [mul_add,mul_left_comm t (ENNReal.ofReal _)]
  exact add_le_add le_rfl (mul_le_mul_right (Msh.running_charge pair pg) _)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
