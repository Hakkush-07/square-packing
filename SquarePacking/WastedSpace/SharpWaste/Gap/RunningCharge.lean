module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GrowthMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single total deletion charge for the running approximation -/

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

def blockMass (U : ℕ → Set ℝ) :=
  ∑ i ∈ Msh.growth, ∫⁻ l in U i, leafJac (f (!j)).flow (f j).flow (Msh.firstLabel i) l

/-- Gain and withdrawal use the initial flux on each step. To change
these deletions to the first leaf, charge the bounded overlap. -/
theorem growth_deletions (pair : TransversePair (f (!j)).flow (f j).flow) (pg : 0 < g) :
    ENNReal.ofReal (1 - cos p) * Msh.blockMass (deletions Msh.onSide) ≤
      ENNReal.ofReal Msh.mesh.exceptional + ENNReal.ofReal (1 - cos p) * (g * ∫⁻ t,
        lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t) := by
  have bound := Finset.sum_le_sum (s := Msh.growth) fun i _ =>
    pair.transport_cost (Msh.firstLabel i) (Msh.labelsAt i) (deletions Msh.onSide i)
  rw [Finset.sum_add_distrib] at bound
  apply (mul_le_mul_right bound _).trans
  rw [mul_add,Finset.mul_sum]
  apply add_le_add
  · rw [Mesh.exceptional,ENNReal.ofReal_sum_of_nonneg (fun i _ => (Msh.mesh.step i).nonneg)]
    apply (Finset.sum_congr rfl (fun i hi => Msh.drop_paid pair hi)).le.trans
    exact Finset.sum_le_sum_of_subset (fun i hi => (Msh.ordinary hi).2.1)
  apply mul_le_mul_right
  apply le_trans _ (origin_flux pair Msh.nodes Msh.grid_order pg)
  exact Finset.sum_le_sum_of_subset (fun i hi => (Msh.ordinary hi).1)

def overhang (i : ℕ) := Msh.nodes.running Msh.onSide i \ Msh.onSide i

theorem running_charge (pair : TransversePair (f (!j)).flow (f j).flow) (pg : 0 < g) :
    ENNReal.ofReal (1 - cos p) * Msh.blockMass Msh.overhang ≤
      g * (ENNReal.ofReal Msh.mesh.exceptional + ENNReal.ofReal (1 - cos p) * (g * ∫⁻ t,
        lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t)) := by
  have bound := Msh.nodes.growth_excess pg Msh.mesh.jumps Msh.onSide
    (fun i => leafJac (f (!j)).flow (f j).flow (Msh.gridLabel i))
  apply (mul_le_mul_right bound _).trans
  rw [mul_left_comm]
  exact mul_le_mul_right (Msh.growth_deletions pair pg) _

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
