module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunningCharge
public import SquarePacking.WastedSpace.SharpWaste.Gap.WholeBlocks
public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryTurns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging the actual widths of withdrawals on whole blocks -/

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

def blockRun (i k : ℕ) :=
  (Msh.intervals (i + k)).pull (f (!j)).flow (f j).flow (Msh.labelsAt i)
    (Msh.labelsAt (i + k)) side

def withdrawals (i : ℕ) :=
  ∑ k ∈ Finset.range g, volume (deletions (Msh.blockRun i) k)

theorem block_start {i k : ℕ} (hi : i ∈ Msh.nodes.wholeStarts) (hk : k < g) :
    Msh.firstLabel (i + k) = Msh.labelsAt i := by
  rw [firstLabel,((Msh.nodes.whole_block hi).2 k hk).2.1]
  rfl

/-- No distortion is needed to compare a physical width with the flux
on its own leaf. The flux density there is at least one. -/
theorem withdrawal_width (pair : TransversePair (f (!j)).flow (f j).flow)
    {i k : ℕ} (hi : i ∈ Msh.nodes.wholeStarts) (hk : k < g) :
    volume (deletions (Msh.blockRun i) k) ≤
      ∫⁻ z in deletions Msh.onSide (i + k),
        leafJac (f (!j)).flow (f j).flow (Msh.firstLabel (i + k)) z := by
  have mi (t) : MeasurableSet (Msh.blockRun i t) :=
    ((Msh.intervals _).pull_interval pair _ _ _).measurableSet
  apply (pair.mass_bounds (Msh.labelsAt i) ((mi k).diff (mi (k + 1)))
    pair.symm.slow).1.trans
  rw [Msh.block_start hi hk,leafMass]
  have eq : leafX (f (!j)).flow (f j).flow (Msh.labelsAt i) ⁻¹' deletions (Msh.blockRun i) k =
      deletions Msh.onSide (i + k) := by
    ext z
    simp only [mem_preimage,deletions,Set.mem_sdiff,blockRun,Snapshot.pull,carryX,
      Function.comp_apply,
      pair.leaf_label,onSide,Snapshot.labels,Nat.add_assoc]
  unfold deletions at eq ⊢
  rw [eq]

/-- On growth blocks all fine withdrawals are charged to the exceptional
budget, including withdrawals at the last fine tick. -/
theorem growth_withdrawals (pair : TransversePair (f (!j)).flow (f j).flow)
    (pg : 0 < g) {U : Finset ℕ} (sub : U ⊆ Msh.nodes.wholeStarts) (growth : U ⊆ Msh.growth) :
    ENNReal.ofReal (1 - cos p) * (∑ i ∈ U, Msh.withdrawals i) ≤
      ENNReal.ofReal Msh.mesh.exceptional + ENNReal.ofReal (1 - cos p) * (g * ∫⁻ t,
        lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t) := by
  apply le_trans _ (Msh.growth_deletions pair pg)
  apply mul_le_mul_right
  apply le_trans _ (Msh.nodes.whole_sum_on sub (T := Msh.growth)
    (fun i hi k hk => Msh.nodes.growth_all (growth hi)
      (((Msh.nodes.whole_block (sub hi)).2 k hk).2.2))
    (fun i => ∫⁻ z in deletions Msh.onSide i,
      leafJac (f (!j)).flow (f j).flow (Msh.firstLabel i) z))
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk =>
    Msh.withdrawal_width pair (sub hi) (Finset.mem_range.mp hk)

/-- Across arbitrary blocks, even a large reset pays for clock errors
only on the withdrawn width. -/
theorem total_withdrawals (pair : TransversePair (f (!j)).flow (f j).flow)
    (pg : 0 < g) {U : Finset ℕ} (sub : U ⊆ Msh.nodes.wholeStarts) :
    let T := rate * (S * x ^ 24)
    ENNReal.ofReal (1 - cos p) * (∑ i ∈ U, Msh.withdrawals i) ≤
      ENNReal.ofReal (T + b ^ 3 * T) + ENNReal.ofReal (1 - cos p) * (g * ∫⁻ t,
        lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t) := by
  intro T
  let charge (i : ℕ) := ∫⁻ z in deletions Msh.onSide i,
    leafJac (f (!j)).flow (f j).flow (Msh.firstLabel i) z
  have bound : (∑ i ∈ U, Msh.withdrawals i) ≤ ∑ i ∈ Msh.timed, charge i :=
    (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk =>
      Msh.withdrawal_width pair (sub hi) (Finset.mem_range.mp hk)).trans
        (Msh.nodes.whole_sum sub charge)
  have transfer := Finset.sum_le_sum (s := Msh.timed) fun i _ =>
    pair.transport_cost (Msh.firstLabel i) (Msh.labelsAt i) (deletions Msh.onSide i)
  rw [Finset.sum_add_distrib] at transfer
  apply (mul_le_mul_right (bound.trans transfer) _).trans
  rw [mul_add,Finset.mul_sum]
  refine add_le_add ?_ (mul_le_mul_right (origin_flux pair Msh.nodes Msh.grid_order pg) _)
  have inc : Msh.timed ⊆ Msh.mesh.indices := fun i hi =>
    Msh.actual.1.symm ▸ (Finset.mem_filter.mp hi).1
  apply (Finset.sum_congr rfl (fun i _ => Msh.drop_eq pair i)).le.trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Msh.mesh.step i).deleted)]
  exact ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg inc
    (fun i _ _ => (Msh.mesh.step i).deleted)).trans Msh.mesh.drops)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
